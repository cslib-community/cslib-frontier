/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.ForkingRunner
public import CslibFrontier.Crypto.Protocols.AOSRingSig.ForkingAdversary
public import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Shared Word-Level Forking Reduction Runner and Discrete-Logarithm Bridge

This module provides the shared executable signing simulator (`RingForkRunner`), strict-PPT
forking adversary (`RingForkAdversary`), and discrete-logarithm reduction bridge
(`RingForkBridge`) instantiated by both CDS-style and homogeneous Schnorr AOS fixed-ring EUF-CMA
proofs.

## Scope

Infrastructure only: parameterizes the two-pass forking reduction over a fixed-ring,
no-corruption signing oracle (`ringForkStepPure`) and leaves protocol-specific extractors and
hybrid bounds to `AOSRingSig.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.RingForkState`: state of the deterministic forkable oracle
  runner (`table`, `roKeys`, `log`, `count`, `used`).
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkStepPure`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkRun`: polynomial-time oracle simulation step and
  full replay runner.
* `Cslib.Crypto.Protocols.AOSRingSig.ringForkAdversary`,
  `Cslib.Crypto.Protocols.AOSRingSig.ringForkProgram`: uniform strict-PPT two-pass discrete-log
  forking adversary and raw `BitString` forking wrapper.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.isPPTOn_ringForkRun`: uniform strict-PPT certificate for
  `ringForkRun`.
* `Cslib.Crypto.Protocols.AOSRingSig.ringEufCma_of_discreteLog_bridge`: shared reduction from
  fixed-ring word-ROM `RingEUFCMA` to `PrimeOrderGroupFamily.DiscreteLog`.
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section RingForkBridge

open PrimeOrderGroupFamily Turing.MultiTapeTM Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

variable (F : PrimeOrderGroupFamily)

private lemma ringFork_fork_coord_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc)
    (hcoord : ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
        (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    ((ringIdealKeyGen F d m).bind fun keys =>
      (forkD keys.1).map fun p => p.2.isSome) true ≤
      ((ringIdealKeyGen F d m).bind fun keys =>
        (forkD keys.1).map fun p =>
          (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome) true := by
  intro m Q forkD
  refine PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  obtain ⟨hlen, _, hsk⟩ := mem_support_ringIdealKeyGen F hkeys
  have hring : ∃ ring : Fin m → F.Carrier d, keys.1 = List.ofFn fun i => F.encode d (ring i) :=
    ⟨fun i => (Classical.choose (hsk i)) • F.generator d,
      List.ext_getElem (by simp [hlen]) fun i hi _ => by
        have hm' : i < m := by simpa [hlen] using hi
        have he := (Classical.choose_spec (hsk ⟨i, hm'⟩)).1
        simpa [List.getElem?_eq_getElem hi] using he⟩
  simp only [forkD, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun aux _ =>
    PMF.bind_apply_mono_on_support _ _ fun items _ =>
      PMF.bind_apply_mono_on_support _ _ fun coins _ =>
        PMF.bind_apply_mono_on_support _ _ fun h1 _ =>
          PMF.bind_apply_mono_on_support _ _ fun h2 _ => ?_
  simp only [PMF.pure_map, PMF.pure_apply]
  cases hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false) Q
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, keys.1, items, coins, aux) h1 h2 with
  | none => simp
  | some p =>
    rcases p with ⟨j, rw1, rw2⟩
    have hc := hcoord keys.1 items coins aux h1 h2 j rw1 rw2 hring hon
    dsimp only [m]
    simp only [Option.isSome_some, Option.bind_some, hc]
    simp

private lemma ringFork_fork_coord_div_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n)) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    (((ringIdealKeyGen F d m).bind fun keys =>
      (forkD keys.1).map fun p =>
        (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome) true).toReal / m =
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (forkD ringW).map fun p =>
            decide ((p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2) = some jStar))
      true).toReal := by
  intro m Q forkD
  have hp := prob_eq_jStar_of_indep F (d := d) (m := m) forkD
    (fun ringW p => p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hp
  simp only [PMF.map, Function.comp_def]
  rw [← hp]
  congr 1
  have hid := congrArg (PMF.bind · fun p : Fin m × List (List Bool) =>
    (forkD p.2).bind fun q =>
      PMF.pure (decide ((q.2.bind fun r => coordFn p.2 m q.1 r.2.1.1.2 r.2.2.1.2) = some p.1)))
    (eval_embedDL_eq_ideal F d m)
  simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    using congrArg (fun μ : PMF Bool => μ true) hid.symm

private lemma ringFork_fork_coord_le_fromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n))
    (hExt : ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            (Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
              (aux, r)
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (forkD ringW).map fun p =>
            decide ((p.2.bind fun q => coordFn ringW m p.1 q.2.1.1.2 q.2.2.1.2) = some jStar))
        true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
          let ringW := embedDL F (α • F.generator d) jStar skRest
          (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
            extractFn n d ringW)).map fun guess =>
            decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q forkD
  refine PMF.bind_apply_mono_on_support _ _ fun α _ =>
    PMF.bind_apply_mono_on_support _ _ fun jStar _ =>
      PMF.bind_apply_mono_on_support _ _ fun skRest _ => ?_
  change ((forkD (embedDL F (α • F.generator d) jStar skRest)).map fun p =>
      decide ((p.2.bind fun q => coordFn (embedDL F (α • F.generator d) jStar skRest) m
        p.1 q.2.1.1.2 q.2.2.1.2) = some jStar)) true ≤
    ((ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
      extractFn n d (embedDL F (α • F.generator d) jStar skRest))).map fun guess =>
      decide ((ofBits guess : ZMod (F.order d)) = α)) true
  rw [eval_ringForkFromKey_eq]
  simp only [forkD, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun aux _ =>
    PMF.bind_apply_mono_on_support _ _ fun items _ =>
      PMF.bind_apply_mono_on_support _ _ fun coins _ =>
        PMF.bind_apply_mono_on_support _ _ fun h1 _ =>
          PMF.bind_apply_mono_on_support _ _ fun h2 _ => ?_
  cases hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false) Q
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, embedDL F (α • F.generator d) jStar skRest, items, coins, aux) h1 h2 with
  | none => simp [PMF.pure_apply]
  | some p =>
    rcases p with ⟨j, rw1, rw2⟩
    obtain ⟨hp1, hj1, hp2⟩ := ringFork_onTapes_fromKey_eval F machine c e keyC keyD w ringSize
      isAOS idxFn extractFn n d _ items coins aux h1 h2 j rw1 rw2 hon
    simp only [hp1, hj1, PMF.pure_bind, PMF.pure_map]
    by_cases hc : coordFn (embedDL F (α • F.generator d) jStar skRest) m aux rw1.1.2 rw2.1.2 =
        some jStar
    · have he := hExt α jStar skRest items coins aux h1 h2 j rw1 rw2 hon hc
      rw [hj1] at hp2
      have hrhs : (ringForkRun F machine c e keyC keyD (d, ⟨n,
          encProd F.encDesc (encList encBits) (d, embedDL F (α • F.generator d) jStar skRest),
          ⟨embedDL F (α • F.generator d) jStar skRest, w n, isAOS, items,
            List.take (j : ℕ) (List.ofFn fun i => List.ofFn (h1 i)) ++
              List.drop (j : ℕ) (List.ofFn fun i => List.ofFn (h2 i))⟩,
          coins⟩)).eval = PMF.pure rw2.1.2 := hp2
      rw [hrhs]
      simp only [Option.bind_some, hc, PMF.pure_map, PMF.pure_apply, he,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_zmod_val, decide_true, le_rfl]
    · have hff : decide (coordFn (embedDL F (α • F.generator d) jStar skRest) m aux
          rw1.1.2 rw2.1.2 = some jStar) = false := decide_eq_false hc
      simp only [Option.bind_some, hff, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
      exact bot_le

private lemma ringFork_fork_at_desc_le {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (n : ℕ) (d : F.Desc) (hm : NeZero (ringSize n))
    (hcoord : ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
        (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let forkD := fun ringW : List (List Bool) =>
      (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
        (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
          (BitString.uniformList Q).bind fun coins =>
            Forking.fork (PMF.pure (d, ringW, items, coins, aux))
              (OracleComp.forkingAlgorithm (fun _ => false) Q
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
    ((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true ≤
      (m : ENNReal) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
              let ringW := embedDL F (α • F.generator d) jStar skRest
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d ringW)).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q forkD
  have h1 := ringFork_fork_coord_le F machine c e keyC keyD w ringSize isAOS idxFn coordFn n d
    hcoord
  have h2 := ringFork_fork_coord_div_eq F machine c e keyC keyD w ringSize isAOS idxFn coordFn n d
    hm
  have h3 := ringFork_fork_coord_le_fromKey F machine c e keyC keyD w ringSize isAOS idxFn
    extractFn coordFn n d hm hExt
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.ne)
  have hmTop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  have h1' : ((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true ≤
      ((ringIdealKeyGen F d m).bind fun keys =>
        (((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            (BitString.uniformList Q).bind fun coins =>
              (Forking.fork (PMF.pure (d, keys.1, items, coins, aux))
                (OracleComp.forkingAlgorithm (fun _ => false) Q
                  (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map fun r =>
                (aux, r)).map fun p =>
          (p.2.bind fun q => coordFn keys.1 m p.1 q.2.1.1.2 q.2.2.1.2).isSome)) true := by
    simpa only [forkD, PMF.map_bind, PMF.map_comp, Function.comp_def] using h1
  have hreal :
      (((ringIdealKeyGen F d m).bind fun keys => (forkD keys.1).map Option.isSome) true).toReal ≤
        ((m : ENNReal) * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
              let ringW := embedDL F (α • F.generator d) jStar skRest
              (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                extractFn n d ringW)).map fun guess =>
                decide ((ofBits guess : ZMod (F.order d)) = α)) true).toReal := by
    have h1r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1'
    have h3r := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact (div_le_iff₀' hmPos).mp
      ((div_le_div_of_nonneg_right h1r (by positivity)).trans (h2.le.trans h3r))
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top hmTop (PMF.apply_ne_top _ _))).mp hreal

private lemma ringFork_fork_le_idealDL {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w ringSize : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (setup : ℕ → ProbComp F.Desc) (n : ℕ) (hm : NeZero (ringSize n))
    (hcoord : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let first : PMF (F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :=
      (ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).map fun coins => (d, keys.1, items, coins, aux)
    (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map Option.isSome true ≤
      (m : ENNReal) *
        ((ProbComp.eval (setup n)).bind fun d =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (PMF.uniformOfFintype (Fin m)).bind fun jStar =>
              (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun skRest =>
                let ringW := embedDL F (α • F.generator d) jStar skRest
                (ProbComp.eval (ringForkFromKey F machine c e keyC keyD w ringSize isAOS idxFn
                  extractFn n d ringW)).map fun guess =>
                  decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro m Q first
  have hLHS : (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q
        (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map Option.isSome true =
      ((ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
                fun items =>
              (BitString.uniformList Q).bind fun coins =>
                Forking.fork (PMF.pure (d, keys.1, items, coins, aux))
                  (OracleComp.forkingAlgorithm (fun _ => false) Q
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))).map
            Option.isSome) true := by
    simp only [first, Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind, Function.comp_def]
  rw [hLHS, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (ProbComp.eval (setup n)).support
  · rw [← mul_assoc, mul_comm (m : ENNReal), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ringFork_fork_at_desc_le F machine c e keyC keyD w ringSize isAOS idxFn extractFn coordFn
        n d hm (hcoord d hd) (hExt d hd)) bot_le
  · have hd0 : (ProbComp.eval (setup n)) d = 0 := by simpa [PMF.mem_support_iff] using hd
    simp [hd0]

private lemma isQueryBounded_savedWordReplay_prob {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (pk coins : List Bool) :
    ProbOracleComp.IsQueryBounded
      (ROMSignature.savedWordReplay machine
        (fun op word => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
        c e keyC keyD (n, pk, coins))
      (savedCoinBudget c e keyC keyD n) := by
  exact (ROMSignature.isQueryBounded_savedWordReplay machine
    (fun op word => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pk coins).of_le
    fun q => by cases q <;> simp

lemma roKeys_reverse_eq_queries {α : Type} (d : F.Desc) (ringW : List (List Bool))
    (width : ℕ) (isAOS : Bool) (items : List RingSimRaw) (answers : List (BitString width))
    (defaultAns : BitString width) (prog : OracleComp ROMSignature.RawWordSpec α)
    (st : RingForkState) :
    let ((_, rwSt), rwLog) := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret (ringForkOracleStep F d ringW width isAOS items) prog).run st)
      (answers.drop st.count)
    rwSt.roKeys.reverse = st.roKeys.reverse ++ rwLog := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp [OracleComp.runWithAnswers_pure]
  | query_bind q cont ih =>
    rcases q with ⟨op, word⟩
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    cases op with
    | false =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [pure_bind] <;> exact ih _ _
    | true =>
      dsimp only [ringForkOracleStep, StateT.run]
      simp only [↓reduceIte]
      cases hlk : st.table.lookup word with
      | some ans =>
        simp only [pure_bind]
        exact ih ans st
      | none =>
        have hdrop : (answers.drop st.count).tail = answers.drop (st.count + 1) := by
          rw [List.tail_drop, Nat.add_comm]
        simp only [bind_assoc, pure_bind, OracleComp.runWithAnswers_query_bind, hdrop]
        have hih := ih (List.ofFn ((answers.drop st.count).headD defaultAns))
          { st with
            table := (word, List.ofFn ((answers.drop st.count).headD defaultAns)) :: st.table
            roKeys := word :: st.roKeys
            count := st.count + 1 }
        simpa [StateT.run, List.reverse_cons, List.append_assoc] using hih

lemma forking_onTapes_ringForkProgram_props {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (isAOS : Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (n : ℕ) (d : F.Desc) (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool)
    (aux : ℕ × ℕ)
    (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
    (j : Fin (savedCoinBudget c e keyC keyD n))
    (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool))
    (hon : Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
      (savedCoinBudget c e keyC keyD n)
      (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
      (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2)) :
    let raw := ROMSignature.savedWordReplay machine
      (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
    let ((_, out1), trace1) := rw1
    let ((_, out2), trace2) := rw2
    h1 j ≠ h2 j ∧
      idxFn (d, ringW, w n, aux, out1) = some j.val ∧
      idxFn (d, ringW, w n, aux, out2) = some j.val ∧
      out1 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState) (List.ofFn h1)).1 ∧
      out2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
        ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
          ringForkInitState) (List.ofFn (Forking.splice j h1 h2))).1 ∧
      out1.2.roKeys.reverse = trace1 ∧
      out2.2.roKeys.reverse = trace2 ∧
      j.val < rw1.2.length ∧
      j.val < rw2.2.length ∧
      (∃ q, rw1.2[j.val]? = some q ∧ rw2.2[j.val]? = some q) ∧
      rw1.2.take (j.val + 1) = rw2.2.take (j.val + 1) := by
  intro raw
  dsimp only [Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  split at hon
  · contradiction
  · next j0 heq1 =>
    simp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput] at heq1
    split_ifs at hon with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hon
      rcases hon with ⟨hj0Eq, hr1, hr2⟩
      subst j0
      obtain ⟨hj1, hlt1⟩ := OracleComp.validIndex_eq_some heq1
      obtain ⟨hj2, hlt2⟩ := OracleComp.validIndex_eq_some hc.1
      have hrw1 : rw1.1.2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn h1)).1 := by
        rw [← hr1, runWithAnswers_ringForkProgram_eq]
      have hrw2 : rw2.1.2 = (OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn (Forking.splice j h1 h2))).1 := by
        rw [← hr2, runWithAnswers_ringForkProgram_eq]
      have hro1 : rw1.1.2.2.roKeys.reverse = rw1.2 := by
        have h' := roKeys_reverse_eq_queries F d ringW (w n) isAOS items (List.ofFn h1)
          (fun _ => false) raw ringForkInitState
        rw [← hr1]
        simpa [runWithAnswers_ringForkProgram_eq, ringForkInitState, raw] using h'
      have hro2 : rw2.1.2.2.roKeys.reverse = rw2.2 := by
        have h' := roKeys_reverse_eq_queries F d ringW (w n) isAOS items
          (List.ofFn (Forking.splice j h1 h2)) (fun _ => false) raw ringForkInitState
        rw [← hr2]
        simpa [runWithAnswers_ringForkProgram_eq, ringForkInitState, raw] using h'
      have htake : rw1.2.take (j.val + 1) = rw2.2.take (j.val + 1) := by
        rw [← hr1, ← hr2]
        refine OracleComp.take_runWithAnswers (fun _ => false) _
          (List.ext_getElem (by simp) fun i hi _ => ?_)
        simp only [List.length_take, List.length_ofFn] at hi
        simp only [List.getElem_take, List.getElem_ofFn, Forking.splice, Fin.lt_def]
        split_ifs with hlt
        · rfl
        · exfalso; exact hlt (Nat.lt_of_lt_of_le (by omega) (Nat.min_le_left _ _))
      have h1rw := hr1 ▸ hlt1
      have h2rw := hr2 ▸ hlt2
      have hq2 : rw2.2[j.val]? = some (rw1.2[j.val]'h1rw) := by
        have ht := congrArg (·[j.val]?) htake
        simpa [List.getElem?_take, Nat.lt_succ_self, List.getElem?_eq_getElem h1rw] using ht.symm
      refine ⟨hc.2, ?_, ?_, hrw1, hrw2, hro1, hro2, h1rw, h2rw, ⟨rw1.2[j.val]'h1rw,
        List.getElem?_eq_getElem h1rw, hq2⟩, htake⟩
      · simpa [runWithAnswers_ringForkProgram_eq, ← hr1] using hj1
      · simpa [runWithAnswers_ringForkProgram_eq, ← hr2] using hj2

lemma uniform_ofBits_mod_eq_le (q w : ℕ) (hwq : 2 ^ w ≤ q) (target : ℕ) :
    ((PMF.uniformOfFintype (BitString w)).map fun h =>
      decide (target == ofBits (List.ofFn h) % q)) true ≤ (2 ^ w : ENNReal)⁻¹ := by
  rw [PMF.map, Function.comp_def]
  refine (PMF.uniformOfFintype_bind_pure_apply_true_le fun h₁ h1 h₂ h2 => ?_).trans_eq
    (by simp [Fintype.card_pi])
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, beq_iff_eq] at h1 h2
  have hmodEq : ofBits (List.ofFn h₁) % q = ofBits (List.ofFn h₂) % q := h1.symm.trans h2
  have hlt₁ : ofBits (List.ofFn h₁) < q :=
    (ofBits_lt_two_pow (List.ofFn h₁)).trans_le (by simpa [List.length_ofFn] using hwq)
  have hlt₂ : ofBits (List.ofFn h₂) < q :=
    (ofBits_lt_two_pow (List.ofFn h₂)).trans_le (by simpa [List.length_ofFn] using hwq)
  rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmodEq
  simpa [toBitString_ofBits] using congrArg (toBitString w) hmodEq

private lemma ringEuf_singleKey_coins_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ring i = sks i • F.generator d) (hskNz : ∀ i, sks i ≠ 0)
    (coins : List Bool) :
    let Q := savedCoinBudget c e keyC keyD n
    let ringW := List.ofFn fun i => F.encode d (ring i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) ringW skWords)
        (ROMSignature.savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))
        ([], [])).bind fun ((msg, sig), st) =>
      (wordCacheRunWith (w n) (verifyAlg d (w n) ringW msg sig) st.1).bind
        fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            ((OracleComp.interpret OracleComp.countingUniform
                (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                  (d, ringW, items, coins, aux))).run 0).bind
              fun run => PMF.pure (OracleComp.validIndex Q run.2
                (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro Q ringW skWords
  have hbase := hIdealReplay (n := n) ring sks hkeys hskNz hwq
    (ROMSignature.savedWordReplay machine
      (fun op word => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
      c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins))
    (isQueryBounded_savedWordReplay_prob machine c e keyC keyD n _ coins)
  have honline := ringFork_banks_equiv_online_finish F machine c e keyC keyD w isAOS idxFn n d
    ringW (checkFinish d ringW (w n))
    (hOnlineCheck n d ringW (by simp [ringW, Nat.pos_of_ne_zero (NeZero.ne m)])) coins
  dsimp only at honline
  have hlenR : ringW.length = m := by simp [ringW]
  rw [hlenR, PMF.bind_const] at honline
  simp only [ROMSignature.runWith_savedWordReplay, OracleComp.runWith_eq_run_interpret] at hbase ⊢
  refine (hbase.trans (add_le_add honline le_rfl)).trans_eq ?_
  simp only [ENNReal.coe_add, ENNReal.coe_inv (by positivity : (2 ^ w n : ℝ≥0) ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  abel

private lemma ringEuf_singleKey_bind_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (keys : List (List Bool) × List (List Bool)) (hk : keys ∈ (ringIdealKeyGen F d m).support)
    (hsksNz : F.encScalar d 0 ∉ keys.2)
    (hlen : (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let Q := savedCoinBudget c e keyC keyD n
    ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
        (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
      fun ((msg, sig), st) =>
        (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
          fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items =>
            (BitString.uniformList Q).bind fun coins =>
              ((OracleComp.interpret OracleComp.countingUniform
                  (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                    (d, keys.1, items, coins, aux))).run 0).bind
                fun run => PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro Q
  obtain ⟨hk1, hk2, hmem⟩ := mem_support_ringIdealKeyGen F hk
  choose sks hsks using hmem
  let ring : Fin m → F.Carrier d := fun i => sks i • F.generator d
  have hrW : keys.1 = List.ofFn fun i => F.encode d (ring i) := List.ext_getElem
    (by simp [hk1]) fun i hi _ => by
      simpa [ring, List.getElem?_eq_getElem hi] using (hsks ⟨i, hk1 ▸ hi⟩).1
  have hskW : keys.2 = List.ofFn fun i => F.encScalar d (sks i) := List.ext_getElem
    (by simp [hk2]) fun i hi _ => by
      simpa [List.getElem?_eq_getElem hi] using (hsks ⟨i, hk2 ▸ hi⟩).2
  have hnz : ∀ i : Fin m, sks i ≠ 0 := fun i hi0 => by
    apply hsksNz
    rw [hskW, List.mem_iff_getElem]
    exact ⟨i.val, by simp [i.isLt], by simp [hi0]⟩
  rw [ringEufCma_replay_eq F machine c e keyC keyD signAlg verifyAlg hreplay n d (w n)
    keys.1 keys.2 hlen, PMF.bind_apply]
  have hcTerm : ∀ coins, BitString.uniformList Q coins * _ ≤ BitString.uniformList Q coins * _ :=
    fun coins => mul_le_mul_of_nonneg_left (by
      simpa only [← hrW, ← hskW] using ringEuf_singleKey_coins_le F isAOS signAlg verifyAlg idxFn
        checkFinish err machine c e keyC keyD w hIdealReplay hOnlineCheck n d m hwq ring sks
        (fun _ => rfl) hnz coins) bot_le
  refine (tsum_le_tsum hcTerm).trans ?_
  simp only [mul_add, tsum_add, mul_left_comm (BitString.uniformList Q _),
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) bot_le) le_rfl
  rw [← PMF.bind_apply, PMF.bind_comm]
  refine congrArg (fun μ => μ true) (congrArg (PMF.bind _) (funext fun aux => ?_))
  exact PMF.bind_comm _ _ _

private lemma ringIdealKeyGen_zero_sk_le (d : F.Desc) (m : ℕ) :
    (ringIdealKeyGen F d m).toOuterMeasure {keys | F.encScalar d 0 ∈ keys.2} ≤
      (m : ENNReal) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let gen : (Fin m → ZMod (F.order d)) → List (List Bool) × List (List Bool) := fun sks =>
    (List.ofFn fun i => F.encode d (sks i • F.generator d),
      List.ofFn fun i => F.encScalar d (sks i))
  have hrep : ringIdealKeyGen F d m =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map gen := by
    simp only [ringIdealKeyGen, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PMF.iid_map, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.map_comp]
    congr 1; funext sks; simp [gen, Function.comp_def, List.map_ofFn]
  have hsub : gen ⁻¹' {keys | F.encScalar d 0 ∈ keys.2} ⊆ ⋃ i : Fin m, {sks | sks i = 0} := by
    intro sks hmem
    change F.encScalar d 0 ∈ List.ofFn (fun i => F.encScalar d (sks i)) at hmem
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (F.encScalar d).injective hi⟩
  have hcoord : ∀ i : Fin m,
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure {sks | sks i = 0} =
        (F.order d : ENNReal)⁻¹ := fun i => by
    classical
    let e : (ZMod (F.order d) × ({j : Fin m // j ≠ i} → ZMod (F.order d))) ≃
        (Fin m → ZMod (F.order d)) :=
      { toFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        invFun := fun f => (f i, fun j => f j.val)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp [j.property])
        right_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj] }
    have hmMap : (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {sks | sks i = 0} =
        ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map (fun f => f i)) 0 := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun f => ?_
      by_cases h : f i = 0 <;> simp [h, eq_comm]
    rw [hmMap, ← uniformOfFintype_map_equiv e, PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, ↓reduceDIte]
    rw [tsum_fintype, Fintype.sum_prod_type]
    have hsum : ∀ x : ZMod (F.order d),
        (∑ y : {j : Fin m // j ≠ i} → ZMod (F.order d),
          if 0 = x then
            (PMF.uniformOfFintype
              (ZMod (F.order d) × ({j : Fin m // j ≠ i} → ZMod (F.order d)))) (x, y)
          else 0) = if 0 = x then (F.order d : ENNReal)⁻¹ else 0 := fun x => by
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_prod,
          Fintype.card_fun, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
        rw [mul_comm (F.order d : ENNReal)⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr (pow_ne_zero _ (F.prime_order d).ne_zero))
            (ENNReal.natCast_ne_top _), one_mul]
      · simp [hx, eq_comm]
    rw [Finset.sum_congr rfl fun x _ => hsum x]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrep, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans hsub)).trans
    ((MeasureTheory.measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

private lemma ringEuf_idealKeyGen_bind_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (w : ℕ → ℕ) (adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) (d : F.Desc) (m : ℕ) [NeZero m] (hwq : 2 ^ w n ≤ F.order d)
    (hlen : ∀ keys ∈ (ringIdealKeyGen F d m).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let Q := savedCoinBudget c e keyC keyD n
    ((ringIdealKeyGen F d m).bind fun keys =>
      (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
          (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
        fun ((msg, sig), st) =>
          (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
            fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        ((ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).bind fun coins =>
                ((OracleComp.interpret OracleComp.countingUniform
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                      (d, keys.1, items, coins, aux))).run 0).bind
                  fun run => PMF.pure (OracleComp.validIndex Q run.2
                    (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  classical
  dsimp only
  rw [PMF.bind_apply, PMF.bind_apply]
  let Q := savedCoinBudget c e keyC keyD n
  let badTerm (keys : List (List Bool) × List (List Bool)) : ENNReal :=
    if F.encScalar d 0 ∈ keys.2 then ringIdealKeyGen F d m keys else 0
  have hbad : (∑' keys, badTerm keys) ≤ (m : ENNReal) * (2 ^ w n : ENNReal)⁻¹ := by
    have hsum : (∑' keys, badTerm keys) =
        (ringIdealKeyGen F d m).toOuterMeasure {keys | F.encScalar d 0 ∈ keys.2} := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun keys => by by_cases h : F.encScalar d 0 ∈ keys.2 <;> simp [badTerm, h]
    rw [hsum]
    refine (ringIdealKeyGen_zero_sk_le F d m).trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hwq)
  have hterm : ∀ keys : List (List Bool) × List (List Bool),
      ringIdealKeyGen F d m keys *
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
            (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
          fun ((msg, sig), st) =>
            (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
              fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤
      ringIdealKeyGen F d m keys *
        ((ringForkAuxFactor isAOS m Q : ENNReal) *
          ((ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).bind fun coins =>
                ((OracleComp.interpret OracleComp.countingUniform
                    (ringForkProgram F machine c e keyC keyD w isAOS idxFn n
                      (d, keys.1, items, coins, aux))).run 0).bind
                  fun run => PMF.pure (OracleComp.validIndex Q run.2
                    (OracleComp.forkNamedPosition run)).isSome) true +
          ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal)) + badTerm keys := fun keys => by
    by_cases hk0 : ringIdealKeyGen F d m keys = 0
    · simp [hk0, badTerm]
    · by_cases hz : F.encScalar d 0 ∈ keys.2
      · have hle1 : ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
            (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
          fun ((msg, sig), st) =>
            (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
              fun (ok, _) => PMF.pure (ok && !st.2.contains msg)) true ≤ 1 := PMF.coe_le_one _ _
        calc _ ≤ ringIdealKeyGen F d m keys * 1 := mul_le_mul_of_nonneg_left hle1 bot_le
          _ = 0 + badTerm keys := by simp [badTerm, hz]
          _ ≤ _ := add_le_add bot_le le_rfl
      · have hk : keys ∈ (ringIdealKeyGen F d m).support := by rw [PMF.mem_support_iff]; exact hk0
        exact (mul_le_mul_of_nonneg_left
          (ringEuf_singleKey_bind_le F isAOS signAlg verifyAlg idxFn checkFinish err machine c e
            keyC keyD w adv hreplay hIdealReplay hOnlineCheck n d m hwq keys hk hz (hlen keys hk))
          bot_le).trans le_self_add
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_add]
  simp only [mul_add, tsum_add, mul_left_comm (ringIdealKeyGen F d m _),
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_inv (by positivity : (2 ^ w n : ℝ≥0) ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_natCast, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hbad))

private lemma ringEuf_fixedN_acc_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) [NeZero (ringSize n)]
    (hwq : ∀ d ∈ (setup n).eval.support, 2 ^ w n ≤ F.order d)
    (hlen : ∀ d ∈ (setup n).eval.support, ∀ keys ∈ (ringIdealKeyGen F d (ringSize n)).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let first : PMF (F.Desc × List (List Bool) × List RingSimRaw × List Bool × (ℕ × ℕ)) :=
      (ProbComp.eval (setup n)).bind fun d =>
        (ringIdealKeyGen F d m).bind fun keys =>
          (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
            (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
              fun items =>
              (BitString.uniformList Q).map fun coins => (d, keys.1, items, coins, aux)
    let algProg := ringForkProgram F machine c e keyC keyD w isAOS idxFn n
    (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) *
        (first.bind fun s =>
          ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run 0).bind fun run =>
            PMF.pure (OracleComp.validIndex Q run.2
              (OracleComp.forkNamedPosition run)).isSome) true +
        (((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
  intro m Q first algProg
  let winWord (d : F.Desc) (keys : List (List Bool) × List (List Bool)) : PMF Bool :=
    (ProbOracleComp.runWith (ringEufCmaStep F signAlg n d (w n) keys.1 keys.2)
        (adv n (encProd F.encDesc (encList encBits) (d, keys.1))) ([], [])).bind
      fun ((msg, sig), st) =>
        (wordCacheRunWith (w n) (verifyAlg d (w n) keys.1 msg sig) st.1).bind
          fun (ok, _) => PMF.pure (ok && !st.2.contains msg)
  have hkg : (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true ≤
      ((setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind (winWord d)) true +
        ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ENNReal) := by
    simp only [ringEufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ d : F.Desc, (setup n).eval d * ((ProbComp.eval (ringKeyGen F n d m)).bind
        (winWord d)) true ≤ (setup n).eval d * (((ringIdealKeyGen F d m).bind (winWord d)) true +
          ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ENNReal)) := fun d =>
      mul_le_mul_of_nonneg_left (by
        have hc := CloseTo.bind_left (closeTo_ringKeyGen F n d m).symm (winWord d) {true}
        simpa [PMF.toOuterMeasure_apply_singleton] using hc) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl]
  have hbind : (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
      (algProg s)).run 0).bind fun run => PMF.pure (OracleComp.validIndex Q run.2
        (OracleComp.forkNamedPosition run)).isSome) =
      (setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind fun keys =>
        (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
          (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind
            fun items => (BitString.uniformList Q).bind fun coins =>
              ((OracleComp.interpret OracleComp.countingUniform
                  (algProg (d, keys.1, items, coins, aux))).run 0).bind fun run =>
                PMF.pure (OracleComp.validIndex Q run.2
                  (OracleComp.forkNamedPosition run)).isSome := by
    simp only [first, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hforkAcc : ((setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind (winWord d)) true ≤
      (ringForkAuxFactor isAOS m Q : ENNReal) * (first.bind fun s =>
        ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex Q run.2
            (OracleComp.forkNamedPosition run)).isSome) true +
        ((err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    rw [hbind, PMF.bind_apply, PMF.bind_apply]
    have hterm : ∀ d, (setup n).eval d * ((ringIdealKeyGen F d m).bind (winWord d)) true ≤
        (setup n).eval d * ((ringForkAuxFactor isAOS m Q : ENNReal) * _ + _) := fun d => by
      by_cases hd0 : (setup n).eval d = 0
      · simp [hd0]
      · have hd : d ∈ (setup n).eval.support := by rw [PMF.mem_support_iff]; exact hd0
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Q, winWord, algProg, encProd] using ringEuf_idealKeyGen_bind_le F isAOS
            signAlg verifyAlg idxFn checkFinish err machine c e keyC keyD w adv hreplay
            hIdealReplay hOnlineCheck n d m (hwq d hd) (hlen d hd)) bot_le
    refine (tsum_le_tsum hterm).trans ?_
    simp only [Q, algProg, mul_add, tsum_add, mul_left_comm ((setup n).eval _),
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact le_rfl
  refine hkg.trans ((add_le_add hforkAcc le_rfl).trans_eq ?_)
  simp only [ENNReal.coe_add]; abel

private lemma ringEuf_fixedN_le (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (setup : ℕ → ProbComp F.Desc) (w ringSize : ℕ → ℕ)
    (adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hreplay : ∀ (n : ℕ) (pk : List Bool), pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * (((encProd encUnary encBits) (n, pk)).length + 1) ^ e))
                ((encProd encUnary encBits) (n, pk))) s)
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let rw := OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
          ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
            ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rw.1.2.table, rw.1.2.log) rw.1.1.1 rw.1.1.2) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rw.2.length
                (idxFn (d, ringW, w n, aux, rw.1))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (n : ℕ) [NeZero (ringSize n)]
    (hcoord : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        (coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2).isSome = true)
    (hExt : ∀ d ∈ (ProbComp.eval (setup n)).support,
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        coordFn ringW (ringSize n) aux rw1.1.2 rw2.1.2 = some jStar →
        extractFn (d, ringW, w n, aux, rw1.1.2, rw2.1.2) = F.encScalar d α)
    (hwq : ∀ d ∈ (setup n).eval.support, 2 ^ w n ≤ F.order d)
    (hlen : ∀ d ∈ (setup n).eval.support, ∀ keys ∈ (ringIdealKeyGen F d (ringSize n)).support,
      (encProd F.encDesc (encList encBits) (d, keys.1)).length ≤ keyC * (n + 1) ^ keyD) :
    let m := ringSize n
    let Q := savedCoinBudget c e keyC keyD n
    let K := ringForkAuxFactor isAOS m Q
    let dlProb := (F.discreteLogGame (fun k => (setup k).eval)
      (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn)
      n).succProbability
    ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal ≤
      (K : ℝ) * ((Q : ℝ) / (2 ^ w n : ℝ) +
        Real.sqrt ((Q : ℝ) * ((m : ℝ) * (2 * (dlProb : ℝ) + (m : ℝ) * (1 / 2 ^ n : ℝ))))) +
        ((m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
          (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) := by
  intro m Q K dlProb
  let first := (setup n).eval.bind fun d => (ringIdealKeyGen F d m).bind fun keys =>
    (ProbComp.eval (ringForkAuxSample m Q isAOS)).bind fun aux =>
      (ProbComp.eval (OracleComp.replicate Q (sampleRingSimRaw F n d m (w n)))).bind fun items =>
        PMF.map (fun coins => (d, keys.1, items, coins, aux)) (BitString.uniformList Q)
  let algProg := ringForkProgram F machine c e keyC keyD w isAOS idxFn n
  let ε : ℝ≥0 := (m : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err Q m n (w n) + (2 ^ w n : ℝ≥0)⁻¹ +
    (m : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹
  have hp := ringEuf_fixedN_acc_le F isAOS signAlg verifyAlg idxFn checkFinish err machine c e
    keyC keyD setup w ringSize adv hreplay hIdealReplay hOnlineCheck n hwq hlen
  have hKpos : 0 < K := by
    have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hq0 : 0 < max Q 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1)
    cases isAOS
    · simp only [K, ringForkAuxFactor]; exact Nat.one_pos
    · simp only [K, ringForkAuxFactor]; exact mul_pos (mul_pos (by decide) hm0) hq0
  have hKne : (K : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hp' : ((K : ENNReal)⁻¹ *
        (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true) ≤
      (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform (algProg s)).run
        0).bind fun run => PMF.pure (OracleComp.validIndex Q run.2
        (OracleComp.forkNamedPosition run)).isSome) true + ((K : ENNReal)⁻¹ * (ε : ENNReal)) := by
    calc ((K : ENNReal)⁻¹ * _)
        ≤ (K : ENNReal)⁻¹ * ((K : ENNReal) * _ + (ε : ENNReal)) :=
          mul_le_mul_of_nonneg_left hp bot_le
      _ = ((K : ENNReal)⁻¹ * (K : ENNReal)) * _ + (K : ENNReal)⁻¹ * (ε : ENNReal) := by
          rw [mul_add, mul_assoc]
      _ = _ := by rw [ENNReal.inv_mul_cancel hKne (ENNReal.natCast_ne_top K), one_mul]
  let succ : ENNReal :=
    (m : ENNReal) * ((2 : ENNReal) * (dlProb : ENNReal) + (m : ENNReal) * (1 / 2 ^ n : ℝ≥0))
  have hfork : (Forking.fork first (OracleComp.forkingAlgorithm (fun _ => false) Q algProg)).map
      Option.isSome true ≤ succ :=
    (ringFork_fork_le_idealDL F machine c e keyC keyD w ringSize isAOS idxFn extractFn
      coordFn setup n inferInstance hcoord hExt).trans
      (mul_le_mul_of_nonneg_left
        (ringFork_idealDL_le_dl F machine c e keyC keyD w ringSize isAOS idxFn extractFn setup n
          inferInstance) bot_le)
  have hreal := OracleComp.toReal_le_add_sqrt_fork_of_le first algProg (fun _ => false)
    (fun s => isQueryBounded_ringForkProgram F machine c e keyC keyD w isAOS idxFn n s)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hKne) ENNReal.coe_ne_top) hp' hfork
    (by simp [succ, ENNReal.mul_ne_top])
  have hmul := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg K)
  have hL : (K : ℝ) * ((K : ENNReal)⁻¹ *
      (ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal =
      ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), one_mul]
  have hR : (K : ℝ) * ((K : ENNReal)⁻¹ * (ε : ENNReal)).toReal = (ε : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hKpos.ne'), one_mul]
  have hcard : (Fintype.card (BitString (w n)) : ℝ) = (2 ^ w n : ℝ) := by simp [Fintype.card_pi]
  have hsuccReal : succ.toReal =
      (m : ℝ) * (2 * (dlProb : ℝ) + (m : ℝ) * (1 / 2 ^ n : ℝ)) := by
    simp [succ, dlProb, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.mul_ne_top]
  rw [hL, mul_add, mul_add, hR] at hmul
  simpa [Q, ε, hcard, hsuccReal, mul_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one,
    one_div] using hmul

lemma negligible_poly_mul {p : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hp : PolynomiallyBounded p) (hε : Negligible ε) :
    Negligible (fun n => (p n : ℝ≥0) * ε n) := by
  simpa only [mul_comm] using hε.polynomiallyBounded_mul hp

private lemma ringEufCma_ub_negligible {Q m w : ℕ → ℕ} {dlProb : ℕ → ℝ≥0}
    {err : ℕ → ℕ → ℕ → ℕ → ℝ≥0} (isAOS : Bool)
    (hqPoly : PolynomiallyBounded Q) (hmPoly : PolynomiallyBounded m)
    (hdlNeg : Negligible dlProb)
    (herrNeg : Negligible (fun n => err (Q n) (m n) n (w n))) :
    Negligible (fun n =>
      (ringForkAuxFactor isAOS (m n) (Q n) : ℝ≥0) *
        ((Q n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) +
          NNReal.sqrt ((Q n : ℝ≥0) * ((m n : ℝ≥0) *
            (2 * dlProb n + (m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))))) +
        ((m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (m n) n (w n) +
          (1 / 2 ^ n : ℝ≥0) + (m n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))) := by
  have hpow : Negligible (fun n => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div, inv_pow] using negligible_geometric (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  have hKPoly : PolynomiallyBounded (fun n => ringForkAuxFactor isAOS (m n) (Q n)) := by
    cases isAOS with
    | false => simpa [ringForkAuxFactor] using PolynomiallyBounded.const 1
    | true =>
      refine (((PolynomiallyBounded.const 4).mul hmPoly).mul
          (hqPoly.add (PolynomiallyBounded.const 1))).mono_of_le fun n => ?_
      have hmax : max (Q n) 1 ≤ Q n + 1 := max_le (Nat.le_succ _) (Nat.le_add_left _ _)
      simpa [ringForkAuxFactor, mul_assoc] using Nat.mul_le_mul_left (4 * m n) hmax
  have hqPow := negligible_poly_mul hqPoly hpow
  have hrPow := negligible_poly_mul hmPoly hpow
  have hdl2 := (hdlNeg.const_mul 2).add hrPow
  have hrad := negligible_poly_mul hqPoly (negligible_poly_mul hmPoly hdl2)
  have hmain := negligible_poly_mul hKPoly (hqPow.add hrad.sqrt)
  exact hmain.add (((hrPow.add herrNeg).add hpow).add hrPow)

/-- Shared discrete-logarithm reduction bridge proving fixed-ring word-ROM `RingEUFCMA` for either
CDS-style (`isAOS = false`) or homogeneous Schnorr AOS (`isAOS = true`) ring signatures from an
executable fork-index selector, secret-key extractor, hybrid bound, and online finish check. -/
lemma ringEufCma_of_discreteLog_bridge
    {setup : ℕ → ProbComp F.Desc} (hsetup : IsPPT F.encDesc (fun n _ => setup n))
    (hDL : F.DiscreteLog (fun n => (setup n).eval))
    {w ringSize : ℕ → ℕ}
    (hwComp : ComputableInPolyTime w encUnary encUnary)
    (hringComp : ComputableInPolyTime ringSize encUnary encUnary)
    (hringPos : ∀ n, 0 < ringSize n) (hw : ∀ n, n ≤ w n)
    (hwq : ∀ n, ∀ d ∈ (setup n).eval.support, 2 ^ (w n) ≤ F.order d)
    (isAOS : Bool)
    (signAlg : ℕ → F.Desc → ℕ → List (List Bool) → ℕ → List Bool → List Bool →
      FunctionOracleComp Unit (List Bool))
    (verifyAlg :
      F.Desc → ℕ → List (List Bool) → List Bool → List Bool → FunctionOracleComp Unit Bool)
    (idxFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) → Option ℕ)
    (extractFn : F.Desc × List (List Bool) × ℕ × (ℕ × ℕ) ×
      ((List Bool × List Bool) × RingForkState) ×
      ((List Bool × List Bool) × RingForkState) → List Bool)
    (coordFn : List (List Bool) → (m : ℕ) → (ℕ × ℕ) →
      ((List Bool × List Bool) × RingForkState) →
      ((List Bool × List Bool) × RingForkState) → Option (Fin m))
    (checkFinish : F.Desc → List (List Bool) → ℕ →
      (List (List Bool × List Bool) × List (List Bool)) → List Bool → List Bool → PMF Bool)
    (err : ℕ → ℕ → ℕ → ℕ → ℝ≥0)
    (hidxComp : ComputableInPolyTime idxFn (encRingForkIdxIn F) (encOption encUnary))
    (hExtComp : ComputableInPolyTime extractFn
      (encProd F.encDesc (encProd (encList encBits) (encProd encNat
        (encProd (encProd encUnary encUnary)
          (encProd encRingForkOut encRingForkOut)))))
      encBits)
    (herrNeg : ∀ Q m : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded m →
      Negligible (fun n => err (Q n) (m n) n (w n)))
    (hIdealReplay : ∀ {n : ℕ} {d : F.Desc} {w0 m Q : ℕ} [NeZero m]
      (ring : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d)),
      (∀ i, ring i = sks i • F.generator d) → (∀ i, sks i ≠ 0) → 2 ^ w0 ≤ F.order d →
      ∀ (prog : FunctionOracleComp Bool (List Bool × List Bool)),
        ProbOracleComp.IsQueryBounded prog Q →
        let ringW := List.ofFn fun i => F.encode d (ring i)
        let skWords := List.ofFn fun i => F.encScalar d (sks i)
        ((ProbOracleComp.runWith (ringEufCmaStep F signAlg n d w0 ringW skWords) prog
            ([], [])).bind fun ((msg, sig), st) =>
          (wordCacheRunWith w0 (verifyAlg d w0 ringW msg sig) st.1).bind fun (ok, _) =>
            PMF.pure (ok && !st.2.contains msg)) true ≤
          ((ProbOracleComp.runWith (fun q s => ringForkStepSampleExp F isAOS d n w0 ringW q s)
              prog ([], [])).bind fun ((msg, sig), st) =>
            checkFinish d ringW w0 st msg sig) true + (err Q m n w0 : ENNReal))
    (hOnlineCheck : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
      (n : ℕ) (d : F.Desc) (ringW : List (List Bool)), 0 < ringW.length →
      ∀ (items : List RingSimRaw) (coins : List Bool)
        (ans : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n)),
        let Q := savedCoinBudget c e keyC keyD n
        let raw := ROMSignature.savedWordReplay machine
          (fun op word => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, word))
          c e keyC keyD (n, encProd F.encDesc (encList encBits) (d, ringW), coins)
        let (((rwMsg, rwSig), rwSt), rwLog) :=
          OracleComp.runWithAnswers (fun _ : Fin (w n) => false)
            ((OracleComp.interpret (ringForkOracleStep F d ringW (w n) isAOS items) raw).run
              ringForkInitState) (List.ofFn ans)
        (checkFinish d ringW (w n) (rwSt.table, rwSt.log) rwMsg rwSig) true ≤
          (ringForkAuxFactor isAOS ringW.length Q : ENNReal) *
            ((ProbComp.eval (ringForkAuxSample ringW.length Q isAOS)).bind fun aux =>
              PMF.pure (OracleComp.validIndex Q rwLog.length
                (idxFn (d, ringW, w n, aux, ((rwMsg, rwSig), rwSt)))).isSome) true +
            (2 ^ w n : ENNReal)⁻¹)
    (hcoord : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
      [NeZero (ringSize n)] (d : F.Desc), d ∈ (ProbComp.eval (setup n)).support →
      ∀ (ringW : List (List Bool)) (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        (∃ ring : Fin (ringSize n) → F.Carrier d,
          ringW = List.ofFn fun i => F.encode d (ring i)) →
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        let ((_, out1), _) := rw1
        let ((_, out2), _) := rw2
        (coordFn ringW (ringSize n) aux out1 out2).isSome = true)
    (hExt : ∀ {k : ℕ} {Control : Type}
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
      [NeZero (ringSize n)] (d : F.Desc), d ∈ (ProbComp.eval (setup n)).support →
      ∀ (α : ZMod (F.order d)) (jStar : Fin (ringSize n))
        (skRest : Fin (ringSize n) → ZMod (F.order d))
        (items : List RingSimRaw) (coins : List Bool) (aux : ℕ × ℕ)
        (h1 h2 : Fin (savedCoinBudget c e keyC keyD n) → BitString (w n))
        (j : Fin (savedCoinBudget c e keyC keyD n))
        (rw1 rw2 : (Option ℕ × ((List Bool × List Bool) × RingForkState)) × List (List Bool)),
        let ringW := embedDL F (α • F.generator d) jStar skRest
        Forking.onTapes (OracleComp.forkingAlgorithm (fun _ => false)
          (savedCoinBudget c e keyC keyD n)
          (ringForkProgram F machine c e keyC keyD w isAOS idxFn n))
          (d, ringW, items, coins, aux) h1 h2 = some (j, rw1, rw2) →
        let ((_, out1), _) := rw1
        let ((_, out2), _) := rw2
        coordFn ringW (ringSize n) aux out1 out2 = some jStar →
        extractFn (d, ringW, w n, aux, out1, out2) = F.encScalar d α) :
    RingEUFCMA F signAlg verifyAlg setup w ringSize := by
  refine Game.Indistinguishable.of_negligible_succProbability fun adv hadv => ?_
  have hsetupLen : ∃ c₀ e₀, ∀ n, ∀ d ∈ (setup n).eval.support,
      (F.encDesc d).length ≤ c₀ * (n + 1) ^ e₀ := by
    obtain ⟨c₀, e₀, hlen⟩ := hsetup.on.length_le
    refine ⟨c₀ * 3 ^ e₀, e₀, fun n d hd => ?_⟩
    have h0 := hlen (n, []) d hd
    have hlenA : (encProd encUnary encBits (n, [])).length + 1 ≤ 3 * (n + 1) := by simp; omega
    exact h0.trans ((Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hlenA e₀)).trans_eq
      (by rw [Nat.mul_pow]; ring))
  have hringBd : ∃ rC rD, ∀ n, ringSize n ≤ rC * (n + 1) ^ rD := by
    obtain ⟨rC, rD, hlen⟩ := hringComp.isPPTOn.length_le
    exact ⟨rC, rD, fun n => by simpa using hlen n (ringSize n) (by simp)⟩
  have hringPoly : PolynomiallyBounded ringSize := by
    obtain ⟨rC, rD, hr⟩ := hringBd; exact polynomiallyBounded_iff_le.mpr ⟨rC, rD, hr⟩
  obtain ⟨keyC, keyD, hkeyLen⟩ := exists_poly_length_groupRing F hsetupLen hringBd
  obtain ⟨k, Control, _, machine, c, e, _, _, hreplay⟩ :=
    hadv.exists_savedCoins_of_length_le keyC keyD
  let Q := savedCoinBudget c e keyC keyD
  let dlProb : ℕ → ℝ≥0 := fun n => (F.discreteLogGame (fun m => (setup m).eval)
    (ringForkAdversary F machine c e keyC keyD w ringSize isAOS idxFn extractFn) n).succProbability
  have hdlNeg : Negligible dlProb := hDL _ (isPPTOn_ringForkAdversary F machine c e keyC keyD
    hwComp hringComp isAOS hidxComp hExtComp)
  have hqPoly := polynomiallyBounded_savedCoinBudget c e keyC keyD
  refine negligible_of_le (ringEufCma_ub_negligible isAOS hqPoly hringPoly hdlNeg
    (herrNeg Q ringSize hqPoly hringPoly)) fun n => ?_
  have : NeZero (ringSize n) := ⟨Nat.ne_of_gt (hringPos n)⟩
  have hfix := ringEuf_fixedN_le F isAOS signAlg verifyAlg idxFn extractFn coordFn checkFinish err
    machine c e keyC keyD setup w ringSize adv hreplay hIdealReplay
    (hOnlineCheck machine c e keyC keyD) n (fun d hd => hcoord machine c e keyC keyD n d hd)
    (fun d hd => hExt machine c e keyC keyD n d hd) (hwq n)
    fun d hd keys hk => by
      obtain ⟨hk1, _, hmem⟩ := mem_support_ringIdealKeyGen F hk
      exact hkeyLen n d keys.1 hd hk1.le fun pk hpk => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpk
        obtain ⟨a, ha, _⟩ := hmem ⟨i, hk1 ▸ hi⟩
        exact ⟨a, by simpa [List.getElem?_eq_getElem hi] using ha⟩
  have hsuccEq : ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n).succProbability :
      ℝ) = ((ringEufCmaGame F signAlg verifyAlg setup w ringSize adv n) true).toReal :=
    (ENNReal.coe_toReal _).symm.trans
      (congrArg ENNReal.toReal (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)))
  have hpow2 : (2 ^ n : ℝ) ≤ 2 ^ w n := by exact_mod_cast Nat.pow_le_pow_right (by omega) (hw n)
  have hinvNN : (2 ^ w n : ℝ≥0)⁻¹ ≤ (1 / 2 ^ n : ℝ≥0) :=
    NNReal.coe_le_coe.mp (by simpa [one_div] using inv_anti₀ (by positivity) hpow2)
  have h1 : (Q n : ℝ) / (2 ^ w n : ℝ) ≤ (Q n : ℝ) * (1 / 2 ^ n : ℝ) := by
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow2) (Nat.cast_nonneg _)
  have hrhs : ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (ringSize n) n (w n) +
      (2 ^ w n : ℝ≥0)⁻¹ + (ringSize n : ℝ≥0) * (2 ^ w n : ℝ≥0)⁻¹ : ℝ≥0) ≤
      ((ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + err (Q n) (ringSize n) n (w n) +
        (1 / 2 ^ n : ℝ≥0) + (ringSize n : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) :=
    add_le_add (add_le_add le_rfl hinvNN) (mul_le_mul_of_nonneg_left hinvNN bot_le)
  refine NNReal.coe_le_coe.mp ?_
  rw [hsuccEq]
  refine hfix.trans ?_
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (Nat.cast_nonneg _))
    (NNReal.coe_le_coe.mpr hrhs)

end RingForkBridge

end Cslib.Crypto.Protocols.AOSRingSig
