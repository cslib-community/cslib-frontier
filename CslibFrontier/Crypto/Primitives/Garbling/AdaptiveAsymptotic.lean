/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Adaptive
public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Asymptotic coarse-grained adaptive privacy of garbling schemes

Bellare, Hoang and Rogaway [BellareHoangRogaway2012b], §3.1 (Figure 2), define coarse-grained
adaptive simulation privacy `prv1` (`Scheme.Prv1SimSecure`): the adversary first requests a garbled
function `(F, d)` for `f`, and only afterwards adaptively selects the input `x` to receive `X`.

This module supplies the asymptotic uniform strict-PPT layer on top of
`CslibFrontier.Crypto.Primitives.Garbling.Adaptive`:

* Encodings `encGarbledFn` for `(F, d)` (`GarbledFn`) and `encPrvSimToPrv1State` for the saved
  stage-2 state `PrvSimToPrv1State` of `prvSimToPrv1`;
* Uniform strict-PPT predicates `Prv1Adversary.IsPPT` (three-stage adaptive adversary) and
  `Prv1Simulator.IsPPT` (two-stage stateful simulator);
* `Scheme.Prv1SimSecure` (`∀ A ∃ S`, [BellareHoangRogaway2012b], §3.1, Fig. 2);
* Strict-PPT certification of the selective-to-adaptive reduction (`isPPT_prvSimToPrv1`) and of the
  sequentialized selective simulator (`isPPT_prv1SimulatorToPrv`), yielding the asymptotic
  implication `Scheme.Prv1SimSecure.prvSimSecure` (which composes with
  `Scheme.PrvSimSecure.prvIndSecure` in
  `CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic` to reach selective `prv.ind`).

## Main definitions

* `Cslib.Crypto.Garbling.encGarbledFn`, `Cslib.Crypto.Garbling.encPrvSimToPrv1State`: word
  encodings for `GarbledFn` and `PrvSimToPrv1State`.
* `Cslib.Crypto.Garbling.Prv1Adversary.IsPPT`, `Cslib.Crypto.Garbling.Prv1Simulator.IsPPT`:
  uniform strict-PPT predicates for `Prv1` adversaries and stateful simulators.
* `Cslib.Crypto.Garbling.Scheme.Prv1SimSecure`: asymptotic adaptive simulation privacy (`prv1`).

## Main results

* `Cslib.Crypto.Garbling.isPPT_prvSimToPrv1`: the selective-to-adaptive adversary embedding
  `prvSimToPrv1` preserves uniform strict PPT.
* `Cslib.Crypto.Garbling.isPPT_prv1SimulatorToPrv`: the collapsed selective simulator
  `prv1SimulatorToPrv` preserves uniform strict PPT.
* `Cslib.Crypto.Garbling.Scheme.Prv1SimSecure.prvSimSecure`: adaptive `prv1` simulation privacy
  implies selective `prv.sim` simulation privacy.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM Probability

variable {Fn Λ : Type}

/-! ## Encodings and uniform strict-PPT predicates -/

/-- The encoding of `(F, d)` (`GarbledFn`): `fn` framed, then `decInfo`. -/
enc_structure encGarbledFn : GarbledFn where
  fn : encBits, decInfo : encBits

/-- The encoding of the stage-2 state `PrvSimToPrv1State σ` of `prvSimToPrv1`: `state` by `encσ`,
framed, then `garbled` by `encGarbledFn`. -/
enc_structure encPrvSimToPrv1State (σ : Type) (encσ : σ ↪ List Bool) :
    PrvSimToPrv1State σ where
  state : encσ, garbled : encGarbledFn

/-- A family of three-stage `Prv1` adversaries is uniform strict PPT: one finite fair-coin
machine runs each of `chooseFn`, `chooseInput`, and `guess` at every security parameter, clocked by
a polynomial in the complete encoded stage input (including saved state). -/
structure Prv1Adversary.IsPPT {Fn σ τ : Type} (encFn : Fn ↪ List Bool) (encσ : σ ↪ List Bool)
    (encτ : τ ↪ List Bool) (A : ℕ → Prv1Adversary Fn σ τ) : Prop where
  /-- Stage 1 (`Garble`) is uniform strict PPT on the unary security parameter. -/
  chooseFn : IsPPTOn encUnary (encProd encFn encσ) fun k => (A k).chooseFn
  /-- Stage 2 (`Input`) is uniform strict PPT on `(1^k, st, (F, d))`. -/
  chooseInput : IsPPTOn (encProd encUnary (encProd encσ encGarbledFn)) (encProd encBits encτ)
    fun ⟨k, st, garbled⟩ => (A k).chooseInput st garbled
  /-- Stage 3 (guessing) is uniform strict PPT on `(1^k, st', X?)`. -/
  guess : IsPPTOn (encProd encUnary (encProd encτ (encOption encBits))) encBool
    fun ⟨k, st', X⟩ => (A k).guess st' X

/-- A family of two-stage stateful `Prv1` simulators is uniform strict PPT: `garble` runs in
uniform strict PPT on `(1^k, φ)` and outputs `(F, d)` together with an encoded simulator state
`st : ρ`; `input` runs in uniform strict PPT on `(1^k, st, y)` and outputs `X`. -/
structure Prv1Simulator.IsPPT {Λ ρ : Type} (encΛ : Λ ↪ List Bool) (encρ : ρ ↪ List Bool)
    (S : ℕ → Prv1Simulator Λ ρ) : Prop where
  /-- Stage 1 (`S(1^k, φ, 0)`) is uniform strict PPT on `(1^k, φ)`. -/
  garble : IsPPTOn (encProd encUnary encΛ) (encProd encGarbledFn encρ)
    fun ⟨k, φ⟩ => (S k).garble φ
  /-- Stage 2 (`S(1^k, st, y, 1)`) is uniform strict PPT on `(1^k, st, y)`. -/
  input : IsPPTOn (encProd encUnary (encProd encρ encBits)) encBits
    fun ⟨k, st, y⟩ => (S k).input st y

/-! ## Asymptotic adaptive `prv1` notions -/

/-- **Coarse-grained adaptive simulation privacy** `prv1` of [BellareHoangRogaway2012b], §3.1
(Figure 2), with side information `Φ`: for every uniform strict PPT three-stage adversary `A`
there is a uniform strict PPT stateful two-stage simulator `S` whose `prv1` advantage against `A`
is negligible in the security parameter.

Differs from the source only through the library's formal setting (matching `Scheme.PrvSimSecure`):
* adversaries and stateful simulators are uniform strict PPT Turing machines with arbitrary encoded
  saved state types (`σ`, `τ` for `A`, and `ρ` for `S`);
* advantage is the two-world distance `prv1Advantage` (`2 Pr[Prv1 = 1] - 1` in absolute value);
* functions and side information are typed (`Fn`, `Λ`) and enter efficiency via `encFn`, `encΛ`. -/
@[expose] def Scheme.Prv1SimSecure (G : Scheme Fn) (Φ : SideInfo Fn Λ) (encFn : Fn ↪ List Bool)
    (encΛ : Λ ↪ List Bool) : Prop :=
  ∀ (σ τ : Type) (encσ : σ ↪ List Bool) (encτ : τ ↪ List Bool) (A : ℕ → Prv1Adversary Fn σ τ),
    Prv1Adversary.IsPPT encFn encσ encτ A →
      ∃ (ρ : Type) (encρ : ρ ↪ List Bool) (S : ℕ → Prv1Simulator Λ ρ),
        Prv1Simulator.IsPPT encΛ encρ S ∧
        Negligible fun k => prv1Advantage G Φ k (S k) (A k)

/-! ## Strict-PPT reductions and asymptotic implications -/

/-- The selective-to-adaptive adversary reduction `prvSimToPrv1` preserves uniform strict PPT. -/
theorem isPPT_prvSimToPrv1 {Fn σ : Type} {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encOption encPrvView) encBool encσ B) :
    Prv1Adversary.IsPPT encFn (encProd encBits encσ) (encPrvSimToPrv1State σ encσ)
      fun k => prvSimToPrv1 (B k) where
  chooseFn := by
    have hchoose : IsPPTOn encUnary (encProd (encQuery Fn encFn) encσ)
        (fun k => (B k).choose ()) :=
      hB.choose.preprocess (middle := encProd encUnary encUnit) (prepare := fun k => (k, ()))
        (by polytime)
    have hmap : ComputableInPolyTime (fun p : Query Fn × σ => (p.fst.fn, (p.fst.input, p.snd)))
        (encProd (encQuery Fn encFn) encσ) (encProd encFn (encProd encBits encσ)) := by
      polytime
    exact (hchoose.map hmap).congr fun k => by
      simp only [prvSimToPrv1, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  chooseInput := by
    have hdet : ComputableInPolyTime
        (fun p : ℕ × (List Bool × σ) × GarbledFn => (p.snd.fst.fst, (⟨p.snd.fst.snd, p.snd.snd⟩ :
          PrvSimToPrv1State σ)))
        (encProd encUnary (encProd (encProd encBits encσ) encGarbledFn))
        (encProd encBits (encPrvSimToPrv1State σ encσ)) := by
      polytime
    exact hdet.isPPTOn.congr fun ⟨_, _, _⟩ => rfl
  guess := by
    have hlift : ComputableInPolyTime
        (fun p : (ℕ × PrvSimToPrv1State σ × Option (List Bool)) × List Bool =>
          (⟨p.fst.snd.fst.garbled.fn, p.snd, p.fst.snd.fst.garbled.decInfo⟩ : PrvView))
        (encProd (encProd encUnary (encProd (encPrvSimToPrv1State σ encσ) (encOption encBits)))
          encBits)
        encPrvView := by
      polytime
    have hprep : ComputableInPolyTime
        (fun p : ℕ × PrvSimToPrv1State σ × Option (List Bool) =>
          (p.fst, p.snd.fst.state, p.snd.snd.map fun X =>
            (⟨p.snd.fst.garbled.fn, X, p.snd.fst.garbled.decInfo⟩ : PrvView)))
        (encProd encUnary (encProd (encPrvSimToPrv1State σ encσ) (encOption encBits)))
        (encProd encUnary (encProd encσ (encOption encPrvView))) := by
      refine .prod (by polytime) (.prod (by polytime) ?_)
      exact ComputableInPolyTime.optionMapWithInput (by polytime) hlift
    exact hB.guess.preprocess hprep

/-- The selective simulator `prv1SimulatorToPrv` formed by running the two stages of a uniform
strict PPT stateful `Prv1` simulator in sequence is uniform strict PPT. -/
theorem isPPT_prv1SimulatorToPrv {Λ ρ : Type} {encΛ : Λ ↪ List Bool} {encρ : ρ ↪ List Bool}
    {S : ℕ → Prv1Simulator Λ ρ} (hS : Prv1Simulator.IsPPT encΛ encρ S) :
    IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      fun (k, y, φ) => prv1SimulatorToPrv (S k) y φ := by
  let encStage1 := encProd (encProd encUnary (encProd encBits encΛ)) (encProd encGarbledFn encρ)
  have h1 : IsPPTOn (encProd encUnary (encProd encBits encΛ)) (encProd encGarbledFn encρ)
      (fun p : ℕ × List Bool × Λ => (S p.fst).garble p.snd.snd) :=
    hS.garble.preprocess (middle := encProd encUnary encΛ)
      (prepare := fun p : ℕ × List Bool × Λ => (p.fst, p.snd.snd)) (by polytime)
  have h2 : IsPPTOn encStage1 encBits
      (fun p : (ℕ × List Bool × Λ) × (GarbledFn × ρ) =>
        (S p.fst.fst).input p.snd.snd p.fst.snd.fst) :=
    hS.input.preprocess (middle := encProd encUnary (encProd encρ encBits))
      (prepare := fun p : (ℕ × List Bool × Λ) × (GarbledFn × ρ) =>
        (p.fst.fst, p.snd.snd, p.fst.snd.fst))
      (by polytime)
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool × Λ) × (GarbledFn × ρ)) × List Bool =>
        (⟨q.fst.snd.fst.fn, q.snd, q.fst.snd.fst.decInfo⟩ : PrvView))
      (encProd encStage1 encBits) encPrvView := by
    polytime
  have h3 : IsPPTOn encStage1 encPrvView
      (fun p : (ℕ × List Bool × Λ) × (GarbledFn × ρ) =>
        (fun X => (⟨p.snd.fst.fn, X, p.snd.fst.decInfo⟩ : PrvView)) <$>
          (S p.fst.fst).input p.snd.snd p.fst.snd.fst) :=
    h2.map_with hpost
  have hcomb : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun p : ℕ × List Bool × Λ => do
        let g ← (S p.fst).garble p.snd.snd
        (fun X => (⟨g.fst.fn, X, g.fst.decInfo⟩ : PrvView)) <$> (S p.fst).input g.snd p.snd.fst) :=
    h1.bind_with (second := fun p g =>
      (fun X => (⟨g.fst.fn, X, g.fst.decInfo⟩ : PrvView)) <$> (S p.fst).input g.snd p.snd.fst) h3
  exact hcomb.congr fun ⟨k, y, φ⟩ => by
    simp only [prv1SimulatorToPrv, ProbComp.eval_bind, bind_pure_comp, Functor.map]

/-- Library infrastructure (immediate definition-level implication, not a cited numbered
proposition): adaptive `prv1` simulation privacy implies selective `prv.sim` simulation privacy
via `prvSimToPrv1` and `prv1SimulatorToPrv`. -/
theorem Scheme.Prv1SimSecure.prvSimSecure {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} (h : G.Prv1SimSecure Φ encFn encΛ) :
    G.PrvSimSecure Φ encFn encΛ := by
  intro σ encσ B hB
  obtain ⟨ρ, encρ, S, hS, hneg⟩ :=
    h (List Bool × σ) (PrvSimToPrv1State σ) (encProd encBits encσ)
      (encPrvSimToPrv1State σ encσ) (fun k => prvSimToPrv1 (B k)) (isPPT_prvSimToPrv1 hB)
  refine ⟨fun k => prv1SimulatorToPrv (S k), isPPT_prv1SimulatorToPrv hS, ?_⟩
  simpa only [prvSimAdvantage_prv1SimulatorToPrv_eq] using hneg

end Cslib.Crypto.Garbling
