/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.HardCore
public import CslibFrontier.Crypto.Computational.HardCore.NoUniversal
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Finite step-budget security transfers for hard-core predicates

This module lifts the quantitative reductions of `HardCore` (`hardCore_advantage_le`) and
`HardCore.NoUniversal` (`succProbability_inversionGame_appendPredicate_le`) to resource-indexed
concrete security over `Cslib.Crypto.Game.IndistinguishableWithin`, `Cslib.Crypto.Game.SuccWithin`,
and `Cslib.Crypto.Game.WithinTimeUpTo`, charging explicit machine step overheads for the reduction
wrappers `hardCorePredictor` and `guessBitInverter` without extra reduction-time premises.

**Finite-transfer scope (`#5285`, `#11120`):** `Game.WithinTimeUpTo` constrains halting transition
counts without bounding finite-control state count or description size. These results are therefore
**finite conditional resource transfers** at fixed parameter `n` and step budget `t` rather than
standalone asymptotic recoveries of `HardCore`, `OneWay`, or `PseudorandomGenerator`. For uniform
strict-PPT asymptotic security, use `HardCore.indistinguishable`,
`HardCore.pseudorandomGenerator`, and `OneWay.appendPredicate`.

## Main definitions

* `Cslib.Crypto.hardCorePredictorTime`: explicit step budget charged to `hardCorePredictor`.
* `Cslib.Crypto.guessBitInverterTime`: explicit step budget charged to `guessBitInverter`.

## Main results

* `Cslib.Crypto.exists_computesInTimeOn_keepInput`: polynomial step overhead for retaining a
  polynomial-time datum beside a halting probabilistic result.
* `Cslib.Crypto.exists_hardCorePredictor_stepOverhead`: fixed machine overhead constants
  `(c, d, c₀)` charging `hardCorePredictor` across arbitrary halting distinguishers.
* `Cslib.Crypto.hardCore_indistinguishableWithin_upTo`: finite step-budget transfer from
  a hard-core prediction bound to computational indistinguishability from `hardCoreIdeal`.
* `Cslib.Crypto.hardCore_prg_indistinguishableWithin_upTo`: specialization to a 1-bit PRG for any
  length-preserving uniform-preserving function.
* `Cslib.Crypto.succWithin_inversionGame_appendPredicate`: concrete one-wayness preservation for
  `appendPredicate f b` with explicit `guessBitInverterTime` overhead and factor `2` loss.
* `Cslib.Crypto.not_hardCore_appendPredicate_withinTimeUpTo`: concrete non-vacuity refutation of any
  `ε < 1 / 2` prediction bound for `appendPredicate f b` via `lastBitPredictor`.

## References

* [O. Goldreich, *Foundations of Cryptography (Fragments of a Book – Version 2.03)*, 1998
  draft][Goldreich1998Fragments], Theorem 3.4.1, p. 91.
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Exercise 7.8, p. 306.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing Turing.MultiTapeTM Turing.MultiTapePTM MultiTapeMachine
open scoped NNReal

/-- Step bound charged to `hardCorePredictor adversary trial` at unary parameter `n`, input-word
bound `m`, and underlying distinguisher step bound `t`. -/
def hardCorePredictorTime (c d c₀ n m t : ℕ) : ℕ :=
  4 * (c * (2 * n + m + 2) ^ d) + 2 * t + c₀ + 12

/-- Step bound charged to `guessBitInverter adversary` at unary parameter `n`, image-length bound
`m`, and underlying inverter step bound `t`. -/
def guessBitInverterTime (c d n m t : ℕ) : ℕ :=
  2 * (c * (2 * n + m + 2) ^ d + 1) + t + 4

private theorem computesInTimeOn_prepend_tidy {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    {program : α → ProbComp β} {tk tp : α → ℕ}
    {k₁ : ℕ} {State₁ : Type} [Finite State₁] (tm : MultiTapeTM k₁ Bool State₁) {sk : α → ℕ}
    (htm : ∀ a,
      tm.ComputesTidilyInTimeAndSpace (input a) (delimit (keepEnc (keep a))) (tk a) (sk a))
    (hprog : ComputesInTimeOn input right tp program) :
    ComputesInTimeOn input (encProd keepEnc right) (fun a => tk a + tp a)
      (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hprog
  let e₁ : Fin k₁ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_right k₁ k₂)
  refine ⟨max k₁ k₂, State₁ ⊕ State₂, inferInstance,
    (ofDeterministic (tm.extendTapes e₁)).seq (m₂.extendTapes e₂), fun a => ?_⟩
  obtain ⟨p, hhead, hlast, hpt, _⟩ := computesTidily_iff.mp ((htm a).extendTapes e₁)
  have hprep : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
      (tk a) = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) := by
    have h1 : p.head = (tm.extendTapes e₁).initCfg (input a) :=
      hhead.trans (Cfg.init_eq_wordsCfg _ _).symm
    have h2 : MultiTapeTM.runFrom (tm := tm.extendTapes e₁)
        ((tm.extendTapes e₁).initCfg (input a)) p.time =
        wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) :=
      h1 ▸ (runPath_apply_eq_runFrom p (.last _)).symm.trans hlast
    have hhalt : (MultiTapeTM.runFrom (tm := tm.extendTapes e₁)
        ((tm.extendTapes e₁).initCfg (input a)) p.time).state = none := by rw [h2]; rfl
    exact (MultiTapeTM.runFrom_eq_of_halt (tm.extendTapes e₁) _ hpt hhalt).trans h2
  have hsrc : ∀ final ∈ ((m₂.extendTapes e₂).runClosedConfigFrom (tp a)
      (MultiTapeMachine.initialConfig (m₂.extendTapes e₂) (input a))).eval.support,
      final.tapes.state = none := by
    intro final hmem
    have hcfg : MultiTapeMachine.initialConfig (m₂.extendTapes e₂) (input a) =
        (MultiTapeMachine.initialConfig m₂ (input a)).embed e₂
          (fun _ _ => none) (fun _ => 0) :=
      MultiTapeMachine.initialConfig_extendTapes m₂ e₂ (input a)
    have hrun := MultiTapeMachine.runConfigFrom_embed m₂ e₂
      (fun choices => choices <$> ProbComp.uniform Bool) (fun _ _ => rfl) Empty.elim
      (MultiTapeMachine.initialConfig m₂ (input a)) (fun _ _ => none) (fun _ => 0) (tp a)
    change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom (m₂.extendTapes e₂)
      (fun choices => choices <$> ProbComp.uniform Bool) Empty.elim (tp a)
      (MultiTapeMachine.initialConfig (m₂.extendTapes e₂) (input a)))).support at hmem
    rw [hcfg, hrun, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨final₀, hfinal₀, rfl⟩ := hmem
    exact (hm₂ a).2 final₀ hfinal₀
  refine ⟨?_, seq_prependOutput_halted (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a)
    (tp a) hprep hsrc⟩
  rw [eval_seq_prependOutput (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a) (tp a)
    hprep hsrc, runClosed_extendTapes, ← (hm₂ a).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Encoding.encProd_apply]

/-- Retaining a polynomial-time datum alongside a halting probabilistic computation adds a fixed
polynomial step overhead in the encoded input length. -/
theorem exists_computesInTimeOn_keepInput {α κ : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {keep : α → κ} (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ c d : ℕ, ∀ {β : Type} {right : β ↪ List Bool} {program : α → ProbComp β} {tp : α → ℕ},
      ComputesInTimeOn input right tp program →
      ComputesInTimeOn input (encProd keepEnc right)
        (fun a => c * ((input a).length + 1) ^ d + tp a)
        (fun a => (fun b => (keep a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep a))) input encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨t, s, ht, hs, hcomp⟩ := hdel.exists_bounds
  obtain ⟨c₀, k₁, State₁, _, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  have hbound : PolynomiallyBounded (fun n => 2 * t n + 3 * s n + c₀) :=
    (((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
      (.const c₀)
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hbound
  refine ⟨c, d, fun hprog => (computesInTimeOn_prepend_tidy tm (fun a => htidy a) hprog).mono ?_⟩
  exact fun a => Nat.add_le_add_right (hle _) _

private theorem exists_hardCore_trialPrep_bounds (trial : Bool) :
    ∃ (c d : ℕ) (t s : (ℕ × List Bool) → ℕ),
      (∀ p, t p ≤ c * ((encProd encUnary encBits p).length + 1) ^ d) ∧
      ComputableInTimeAndSpace (fun p : ℕ × List Bool => (p.1, p.2 ++ [trial]))
        (encProd encUnary encBits) (encProd encUnary encBits) t s := by
  have hp : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2 ++ [trial]))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod
      ((ComputableInPolyTime.snd encUnary encBits).bitsAppend (ComputableInPolyTime.const [trial]))
  obtain ⟨tL, sL, htL, _, hcomp⟩ := hp.exists_bounds
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp htL
  exact ⟨c, d, _, _, fun p => hle _, hcomp⟩

private theorem exists_hardCore_trialPost_bounds (trial : Bool) :
    ∃ (c : ℕ) (t s : Bool → ℕ),
      (∀ b, t b ≤ c) ∧
      ComputableInTimeAndSpace (fun accept : Bool => if accept then trial else !trial)
        encBool encBool t s := by
  have hp : ComputableInPolyTime (fun accept : Bool => if accept then trial else !trial)
      encBool encBool := ComputableInPolyTime.of_finite _
  obtain ⟨tL, sL, _, _, hcomp⟩ := hp.exists_bounds
  refine ⟨max (tL (encBool false).length) (tL (encBool true).length), _, _, fun b => ?_, hcomp⟩
  cases b <;> simp

/-- Universal fixed-machine overhead constants `(c, d, c₀)` bounding `hardCorePredictor` for every
halting distinguisher and both trial bits. -/
theorem exists_hardCorePredictor_stepOverhead :
    ∃ c d c₀ : ℕ, ∀ (adversary : Distinguisher) (T : ℕ → ℕ → ℕ),
      ComputesInTime encBool T adversary → ∀ trial : Bool,
      ComputesInTime encBool (fun n m => hardCorePredictorTime c d c₀ n m (T n (m + 1)))
        (hardCorePredictor adversary trial) := by
  obtain ⟨cF, dF, tPF, sPF, hPF, hcompPF⟩ := exists_hardCore_trialPrep_bounds false
  obtain ⟨cT, dT, tPT, sPT, hPT, hcompPT⟩ := exists_hardCore_trialPrep_bounds true
  obtain ⟨c₀F, tGF, sGF, hGF, hcompGF⟩ := exists_hardCore_trialPost_bounds false
  obtain ⟨c₀T, tGT, sGT, hGT, hcompGT⟩ := exists_hardCore_trialPost_bounds true
  refine ⟨max cF cT, max dF dT, max c₀F c₀T, fun adversary T hT trial => ?_⟩
  have henc : ∀ n (w : List Bool), (encProd encUnary encBits (n, w)).length + 1 =
      2 * n + w.length + 2 := fun n w => by enc_len
  have hbranch : ∀ (b : Bool) {cX dX c₀X : ℕ} {tPX sPX : (ℕ × List Bool) → ℕ}
      {tGX sGX : Bool → ℕ},
      (∀ p, tPX p ≤ cX * ((encProd encUnary encBits p).length + 1) ^ dX) →
      ComputableInTimeAndSpace (fun p : ℕ × List Bool => (p.1, p.2 ++ [b]))
        (encProd encUnary encBits) (encProd encUnary encBits) tPX sPX →
      (∀ accept, tGX accept ≤ c₀X) →
      ComputableInTimeAndSpace (fun accept => if accept then b else !b)
        encBool encBool tGX sGX →
      cX ≤ max cF cT → dX ≤ max dF dT → c₀X ≤ max c₀F c₀T →
      ComputesInTime encBool
        (fun n m => hardCorePredictorTime (max cF cT) (max dF dT) (max c₀F c₀T) n m (T n (m + 1)))
        (hardCorePredictor adversary b) := by
    intro b cX dX c₀X tPX sPX tGX sGX hPX hcompPX hGX hcompGX hcX hdX hc₀X
    have hpre : ComputesInTimeOn (encProd encUnary encBits) encBool
        (fun p => 2 * (max cF cT * (2 * p.1 + p.2.length + 2) ^ max dF dT) +
          T p.1 (p.2.length + 1) + 4)
        (fun p => adversary p.1 (p.2 ++ [b])) := by
      refine (hT.on.preprocess hcompPX).mono fun ⟨n, w⟩ => ?_
      have h2 : cX * (2 * n + w.length + 2) ^ dX ≤
          max cF cT * (2 * n + w.length + 2) ^ max dF dT :=
        Nat.mul_le_mul hcX (Nat.pow_le_pow_right (by omega) hdX)
      have h3 : tPX (n, w) ≤ max cF cT * (2 * n + w.length + 2) ^ max dF dT :=
        (hPX (n, w)).trans (by rw [henc]; exact h2)
      simpa only [List.length_append, List.length_singleton] using
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h3) _) 4
    refine (hpre.map hcompGX (tf' := fun _ => max c₀F c₀T) fun _ a _ =>
      (hGX a).trans hc₀X).mono ?_
    intro ⟨n, w⟩
    simp only [hardCorePredictorTime]
    omega
  cases trial
  · exact hbranch false hPF hcompPF hGF hcompGF (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _)
  · exact hbranch true hPT hcompPT hGT hcompGT (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _)

private theorem withinTimeUpTo_hardCorePredictor {c d c₀ : ℕ}
    (hover : ∀ (adversary : Distinguisher) (T : ℕ → ℕ → ℕ),
      ComputesInTime encBool T adversary → ∀ trial : Bool,
      ComputesInTime encBool (fun n m => hardCorePredictorTime c d c₀ n m (T n (m + 1)))
        (hardCorePredictor adversary trial))
    {outLen : ℕ → ℕ} {n t : ℕ} {adversary : Distinguisher}
    (hw : Game.WithinTimeUpTo encBool (fun n => outLen n + 1) n t adversary) (trial : Bool) :
    Game.WithinTimeUpTo encBool outLen n (hardCorePredictorTime c d c₀ n (outLen n) t)
      (hardCorePredictor adversary trial) := by
  obtain ⟨T, hle, hT⟩ := hw
  refine ⟨fun k m => hardCorePredictorTime c d c₀ k m (T k (m + 1)), fun m hm => ?_,
    hover adversary T hT trial⟩
  have hm1 := hle (m + 1) (Nat.add_le_add_right hm 1)
  have hpow : (2 * n + m + 2) ^ d ≤ (2 * n + outLen n + 2) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hmul : c * (2 * n + m + 2) ^ d ≤ c * (2 * n + outLen n + 2) ^ d :=
    Nat.mul_le_mul_left c hpow
  simp only [hardCorePredictorTime]
  omega

/-- **Concrete hard-core indistinguishability transfer.** Any finite `(WithinTimeUpTo, ε)`
unpredictability bound for `predicate` on `f` transfers with proved reduction cost (no
reduction-time premise; finite-transfer scope per the module note), adding fixed machine overhead
`(c, d, c₀)` to concrete computational indistinguishability of `f seed ++ [predicate seed]` from
`hardCoreIdeal f`. -/
theorem hardCore_indistinguishableWithin_upTo
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    {outLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (predictionGame f predicate adversary n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool outLen) ε) :
    ∃ c d c₀ : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
          adversary n))
        (fun adversary n => distinguishingGame (hardCoreIdeal f n) (adversary n))
        (Game.WithinTimeUpTo encBool (fun n => outLen n + 1))
        (fun n t => ε n (hardCorePredictorTime c d c₀ n (outLen n) t)) := by
  obtain ⟨c, d, c₀, hover⟩ := exists_hardCorePredictor_stepOverhead
  refine ⟨c, d, c₀, fun n t adversary hw => ?_⟩
  have hF := hPred n (hardCorePredictorTime c d c₀ n (outLen n) t)
    (hardCorePredictor adversary false) (withinTimeUpTo_hardCorePredictor hover hw false)
  have hT := hPred n (hardCorePredictorTime c d c₀ n (outLen n) t)
    (hardCorePredictor adversary true) (withinTimeUpTo_hardCorePredictor hover hw true)
  refine (hardCore_advantage_le f predicate adversary n).trans ?_
  calc
    (predictionAdvantage f predicate (hardCorePredictor adversary false) n +
        predictionAdvantage f predicate (hardCorePredictor adversary true) n) / 2
      ≤ (ε n (hardCorePredictorTime c d c₀ n (outLen n) t) +
          ε n (hardCorePredictorTime c d c₀ n (outLen n) t)) / 2 := by
        gcongr
    _ = ε n (hardCorePredictorTime c d c₀ n (outLen n) t) := by
        apply NNReal.coe_injective
        push_cast
        ring

/-- **Concrete 1-bit PRG from a hard-core predicate.** When `f` preserves uniform seeds, a
concrete `(WithinTimeUpTo, ε)` hard-core bound yields concrete 1-bit PRG security against
`(n + 1)`-bit distinguishers. -/
theorem hardCore_prg_indistinguishableWithin_upTo
    {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (predictionGame f predicate adversary n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool id) ε) :
    ∃ c d c₀ : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
          adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 1) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => n + 1))
        (fun n t => ε n (hardCorePredictorTime c d c₀ n n t)) := by
  obtain ⟨c, d, c₀, hHard⟩ := hardCore_indistinguishableWithin_upTo hPred
  refine ⟨c, d, c₀, fun n t adversary hw => ?_⟩
  have hideal : hardCoreIdeal f n = BitString.uniformList (n + 1) := by
    change (BitString.uniformList n).bind
      ((fun word => (PMF.uniformOfFintype Bool).map (fun bit => word ++ [bit])) ∘ f) = _
    rw [← PMF.bind_map, huniform, ← BitString.uniformList_snoc n]
  simpa only [eval_prgIdealGame, hideal, id_eq] using hHard n t adversary hw

/-- Fixed overhead constants `(c, d)` charging `guessBitInverter` across arbitrary halting
inverters. -/
theorem exists_guessBitInverter_stepOverhead :
    ∃ c d : ℕ, ∀ (adversary : Inverter) (T : ℕ → ℕ → ℕ),
      ComputesInTime encBits T adversary →
      ComputesInTime encBits (fun n m => guessBitInverterTime c d n m (T n (m + 1)))
        (guessBitInverter adversary) := by
  obtain ⟨c₁, d₁, hkeep⟩ :=
    exists_computesInTimeOn_keepInput (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
  have hp : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × Bool => (q.1.1, q.1.2 ++ [q.2]))
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).fst'.prod
      ((ComputableInPolyTime.fst _ _).snd'.bitsAppend
        ((ComputableInPolyTime.snd _ _).bitsCons (ComputableInPolyTime.const [])))
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hp.exists_bounds
  obtain ⟨c₂, d₂, hleP⟩ := polynomiallyBounded_iff_le.mp htP
  have hfirst : ComputesInTimeOn (encProd encUnary encBits)
      (encProd (encProd encUnary encBits) encBool)
      (fun a => c₁ * ((encProd encUnary encBits a).length + 1) ^ d₁ + 1)
      (fun a => (fun bit => (a, bit)) <$> ProbComp.uniform Bool) :=
    hkeep (ComputesInTimeOn.uniform_bool (encProd encUnary encBits))
  refine ⟨c₁ + c₂ * 3 ^ d₂ + 2, max d₁ d₂, fun adversary T hT => ?_⟩
  have hsecond : ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
      (fun q => 2 * tP ((encProd (encProd encUnary encBits) encBool q).length) +
        T q.1.1 (q.1.2.length + 1) + 4)
      (fun q => adversary q.1.1 (q.1.2 ++ [q.2])) :=
    (hT.on.preprocess hcompP).mono fun q => by simp [List.length_append]
  have hbind := hfirst.bind hsecond (t₂' := fun a =>
      2 * (c₂ * (2 * (2 * a.1 + a.2.length + 2) + 2) ^ d₂) + T a.1 (a.2.length + 1) + 4)
    (fun ⟨n, w⟩ q hq => by
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.eval_uniform] at hq
      obtain ⟨bit, _, hbit⟩ := hq
      rw [← hbit]
      have hlen : (encProd (encProd encUnary encBits) encBool ((n, w), bit)).length + 1 ≤
          2 * (2 * n + w.length + 2) + 2 := by enc_len
      have ht := (hleP _).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hlen d₂))
      dsimp only
      omega)
  refine hbind.mono fun ⟨n, w⟩ => ?_
  have hlen : (encProd encUnary encBits (n, w)).length + 1 = 2 * n + w.length + 2 := by enc_len
  set m := 2 * n + w.length + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have h1 : c₁ * m ^ d₁ ≤ c₁ * m ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hm1 (le_max_left _ _))
  have h2 : c₂ * (2 * m + 2) ^ d₂ ≤ c₂ * 3 ^ d₂ * m ^ max d₁ d₂ := by
    calc c₂ * (2 * m + 2) ^ d₂ ≤ c₂ * (3 * m) ^ d₂ :=
          Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
      _ = c₂ * 3 ^ d₂ * m ^ d₂ := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ c₂ * 3 ^ d₂ * m ^ max d₁ d₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (le_max_right _ _))
  have h3 : 4 ≤ 2 * (2 * m ^ max d₁ d₂) := by
    have : 1 ≤ m ^ max d₁ d₂ := Nat.one_le_pow _ _ hm1
    omega
  dsimp only [guessBitInverterTime]
  change 2 * (c₁ * ((encProd encUnary encBits (n, w)).length + 1) ^ d₁ + 1) +
      (2 * (c₂ * (2 * m + 2) ^ d₂) + T n (w.length + 1) + 4) + 4 ≤
    2 * ((c₁ + c₂ * 3 ^ d₂ + 2) * m ^ max d₁ d₂ + 1) +
      T n (w.length + 1) + 4
  rw [hlen]
  nlinarith

/-- **Concrete one-wayness preservation for `appendPredicate`.** Any `(WithinTimeUpTo, ε)`
inversion bound on `f` yields a concrete bound `2 * ε(guessBitInverterTime)` on
`appendPredicate f b`. -/
theorem succWithin_inversionGame_appendPredicate {f : List Bool → List Bool}
    {b : List Bool → Bool} {outLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hInv : Game.SuccWithin
      (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      (Game.WithinTimeUpTo encBits outLen) ε) :
    ∃ c d : ℕ,
      Game.SuccWithin
        (fun adversary n => ProbComp.eval (inversionGame (appendPredicate f b) adversary n))
        (Game.WithinTimeUpTo encBits (fun n => outLen n + 1))
        (fun n t => 2 * ε n (guessBitInverterTime c d n (outLen n) t)) := by
  obtain ⟨c, d, hover⟩ := exists_guessBitInverter_stepOverhead
  refine ⟨c, d, fun n t adversary hw => ?_⟩
  obtain ⟨T, hle, hT⟩ := hw
  have hRed : Game.WithinTimeUpTo encBits outLen n
      (guessBitInverterTime c d n (outLen n) t) (guessBitInverter adversary) := by
    refine ⟨fun k m => guessBitInverterTime c d k m (T k (m + 1)), fun m hm => ?_,
      hover adversary T hT⟩
    have hm1 := hle (m + 1) (Nat.add_le_add_right hm 1)
    have hpow : (2 * n + m + 2) ^ d ≤ (2 * n + outLen n + 2) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have hmul : c * (2 * n + m + 2) ^ d ≤ c * (2 * n + outLen n + 2) ^ d :=
      Nat.mul_le_mul_left c hpow
    simp only [guessBitInverterTime]
    omega
  exact (succProbability_inversionGame_appendPredicate_le f b adversary n).trans
    (mul_le_mul_of_nonneg_left (hInv n _ _ hRed) zero_le)

/-- **Concrete non-vacuity refutation for `appendPredicate`.** The fixed polynomial-time
`lastBitPredictor` achieves prediction advantage `1 / 2` on `(appendPredicate f b, b)`, refuting any
concrete `ε < 1 / 2` within its step budget. -/
theorem not_hardCore_appendPredicate_withinTimeUpTo :
    ∃ c d : ℕ, ∀ (f : List Bool → List Bool) (b : List Bool → Bool) (outLen : ℕ → ℕ)
      (n : ℕ) {ε : ℕ → ℕ → ℝ≥0}, ε n (c * (2 * n + outLen n + 2) ^ d) < 1 / 2 →
      ¬ Game.IndistinguishableWithin
        (fun adversary k => ProbComp.eval (predictionGame (appendPredicate f b) b adversary k))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (Game.WithinTimeUpTo encBool outLen) ε := by
  have hpoly : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getLastD false)
      (encProd encUnary encBits) encBool :=
    computableInPolyTime_getLastD.comp (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨tL, sL, htL, _, hcomp⟩ := hpoly.exists_bounds
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp htL
  refine ⟨c, d, fun f b outLen n ε hlt hind => ?_⟩
  have hw : Game.WithinTimeUpTo encBool outLen n (c * (2 * n + outLen n + 2) ^ d)
      lastBitPredictor := by
    refine ⟨fun k m => c * (2 * k + m + 2) ^ d, fun m hm =>
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d), ?_⟩
    exact hcomp.computesInTimeOn.mono fun ⟨k, w⟩ => by
      have hlen : (encProd encUnary encBits (k, w)).length + 1 = 2 * k + w.length + 2 := by enc_len
      exact (hle _).trans_eq (by rw [hlen])
  have hbound := hind n (c * (2 * n + outLen n + 2) ^ d) lastBitPredictor hw
  rw [show Game.advantage
      (ProbComp.eval (predictionGame (appendPredicate f b) b lastBitPredictor n))
      (PMF.uniformOfFintype Bool) =
      predictionAdvantage (appendPredicate f b) b lastBitPredictor n from rfl,
    predictionAdvantage_lastBitPredictor] at hbound
  exact absurd (lt_of_le_of_lt hbound hlt) (lt_irrefl _)

end Cslib.Crypto
