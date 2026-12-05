/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.Negligible

/-!
# Concrete two-way security between Diffie–Hellman key exchange and CDH

This module lifts the equivalence of Diffie–Hellman anonymous key exchange and Computational
Diffie–Hellman ([BonehShoup2023], Section 10.4.2, p. 408) in
`CslibFrontier/Crypto/Computational/KeyExchange/KeyGuessing.lean` to concrete `PTMLenBudget`
(`time`, `maxInputLen`, `tapes`, `states`) and `PTMPolyBudget` (`coeff`, `degree`, `tapes`,
`states`) `Game.SuccWithin` transfers over `ComputesInTimeOn`:

1. **Concrete finite-control resource predicates (`WithinCDHTime`, `WithinDHKeyGuessTime`):** A
   target adversary is realized by one uniform fair-coin machine with at most `tapes` work tapes,
   at most `states` finite-control states (`Nat.card State ≤ states`), and halting within `time`
   steps on all encoded inputs at security parameter `n` whose encoded word length is at most
   `maxInputLen` (with zero hardcoded `0`-length specialization). Tracking finite control
   alongside transitions prevents per-parameter unbounded lookup tables (`#11120`). Because
   `F.encCDHInput` and `encProd encUnary F.encDHTranscript` coincide on the underlying words,
   `F.dhToCDHAdversary` and `F.cdhToDHKeyGuesser` transfer `WithinCDHTime` and
   `WithinDHKeyGuessTime` with zero time, length, tape, or state overhead.
2. **Two-way concrete `Game.SuccWithin` reductions:** Exact zero-loss reductions between
   `(F.dhKeyExchange setup).anonKEGame` and `F.cdhGame setup`, and explicit `2 / 2 ^ n` fair-coin
   exponent-sampling loss reductions between `(F.dhKeyExchangeProb setup).anonKEGame` and
   `F.cdhGame setup`.
3. **Asymptotic recovery (`WithinCDHPolyTime`, `WithinDHKeyGuessPolyTime`):** Constant `(coeff,
   degree, tapes, states)` profile transfers recover `F.CDH setup` and `KeyExchange.AnonKESecure`
   for arbitrary setup laws `setup`, and `WithinCDHTime` recovers `F.CDH setup` when `setup` has
   polynomially bounded encoded input lengths and `(tapes, states)` are held fixed.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ComputesInControlTimeOn`: finite-control bounded
  halting fair-coin realization predicate.
* `Cslib.Crypto.PrimeOrderGroupFamily.PTMLenBudget`,
  `Cslib.Crypto.PrimeOrderGroupFamily.PTMPolyBudget`: named concrete resource records tracking
  halting step/length or polynomial-degree parameters together with finite-control `(tapes, states)`
  bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDHKeyGuessTime`: concrete `PTMLenBudget`
  admissibility predicates for `F.CDHAdversary` and `KeyExchange.KeyGuesser`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHPolyTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDHKeyGuessPolyTime`: concrete `PTMPolyBudget`
  step-profile predicates covering unbounded `setup` laws.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.withinCDHTime_dhToCDHAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.withinDHKeyGuessTime_cdhToDHKeyGuesser`: exact zero-overhead
  concrete time transfers in both directions.
* `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchange_succWithin_of_cdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_succWithin_of_dhKeyExchange`: zero-loss concrete
  `Game.SuccWithin` reductions for ideal-sampling Diffie–Hellman.
* `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchangeProb_succWithin_of_cdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_succWithin_of_dhKeyExchangeProb`: `2 / 2 ^ n`
  concrete `Game.SuccWithin` reductions for fair-coin Diffie–Hellman.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCDHTime.not_within_zero_states`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDHKeyGuessTime.not_within_zero_states`: concrete
  zero-state rejection lemmas witnessing finite-control enforcement.
* `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_succWithin_poly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.anonKESecure_dhKeyExchangeProb_of_succWithin_poly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.anonKESecure_dhKeyExchangeProb_of_cdh_succWithin_poly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_dhKeyExchangeProb_succWithin_poly`,
  `Cslib.Crypto.PrimeOrderGroupFamily.cdh_of_succWithin_len`,
  `Cslib.Crypto.PrimeOrderGroupFamily.anonKESecure_dhKeyExchangeProb_of_succWithin_len`:
  asymptotic security recovery from concrete `(c, d)` polynomial-profile and `(t, L)`
  length-bounded `Game.SuccWithin` theorems.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.1 (Attack Game 10.1, Definition 10.1, p. 400) and Section 10.4.2 (pp. 407–408).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open KeyExchange Probability Turing.MultiTapeTM Filter
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Encoding agreement and concrete time predicates -/

private theorem encCDHInput_eq_encProd_encDHTranscript (x : F.CDHInput) :
    F.encCDHInput x =
      encProd encUnary F.encDHTranscript
        (x.secParam, (⟨x.groupParameters, x.leftPublic, x.rightPublic⟩ : F.DHTranscript)) := by
  simp [encCDHInput_apply, encDHTranscript_apply, encProd_apply]

private theorem encProd_encDHTranscript_eq_encCDHInput (p : ℕ × F.DHTranscript) :
    encProd encUnary F.encDHTranscript p =
      F.encCDHInput ⟨p.1, p.2.groupParameters, p.2.aliceShare, p.2.bobShare⟩ :=
  (F.encCDHInput_eq_encProd_encDHTranscript
    ⟨p.1, p.2.groupParameters, p.2.aliceShare, p.2.bobShare⟩).symm

/-- Concrete finite-control `(time, maxInputLen, tapes, states)` budget for length-capped TM
adversaries. Bounding `(tapes, states)` directly on the realizing `MultiTapePTM` prevents
per-parameter unbounded finite-control lookup-table cheating. -/
@[ext] structure PTMLenBudget where
  /-- Maximum halting step count on admitted inputs of bit-length at most `maxInputLen`. -/
  time : ℕ
  /-- Encoded bit-length cutoff at security parameter `n`. -/
  maxInputLen : ℕ
  /-- Maximum work-tape count `k` on the realizing `MultiTapePTM`. -/
  tapes : ℕ
  /-- Maximum finite-control state count `Nat.card State` on the realizing `MultiTapePTM`. -/
  states : ℕ

/-- Concrete finite-control `(coeff, degree, tapes, states)` budget for polynomial step-profile TM
adversaries on arbitrary input lengths. -/
@[ext] structure PTMPolyBudget where
  /-- Multiplicative polynomial step coefficient. -/
  coeff : ℕ
  /-- Polynomial step degree exponent. -/
  degree : ℕ
  /-- Maximum work-tape count `k` on the realizing `MultiTapePTM`. -/
  tapes : ℕ
  /-- Maximum finite-control state count `Nat.card State` on the realizing `MultiTapePTM`. -/
  states : ℕ

/-- Finite-control bounded halting fair-coin realization: one `MultiTapePTM` with at most `tapes`
work tapes and `states` finite-control states (`Nat.card State ≤ states`) realizes `program`
within `t a` steps. -/
@[expose] def ComputesInControlTimeOn {α β : Type} (input : α ↪ List Bool)
    (output : β ↪ List Bool) (t : α → ℕ) (tapes states : ℕ)
    (program : α → ProbComp β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : Turing.MultiTapePTM k Bool State),
    k ≤ tapes ∧ Nat.card State ≤ states ∧
    ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (t a) (machine.initialConfig (input a)))).support,
        final.tapes.state = none

private theorem not_computesInControlTimeOn_zero_states {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {tapes : ℕ} {program : α → ProbComp β} :
    ¬ ComputesInControlTimeOn input output t tapes 0 program := by
  rintro ⟨_, State, hfin, machine, _, hcard, _⟩
  have : Finite State := hfin
  have : Nonempty State := ⟨machine.initial⟩
  exact absurd hcard (Nat.not_le_of_lt Nat.card_pos)

/-- Concrete `PTMLenBudget` time, length, and finite-control predicate for `CDHAdversary`: realized
by one uniform halting fair-coin machine with `k ≤ r.tapes` work tapes and `Nat.card State ≤
r.states` states, halting in at most `r.time` steps on all encoded `CDHInput` values with
`x.secParam = n` and `(F.encCDHInput x).length ≤ r.maxInputLen`. -/
@[expose] def WithinCDHTime (n : ℕ) (r : PTMLenBudget) (adversary : F.CDHAdversary) : Prop :=
  ∃ T : F.CDHInput → ℕ,
    (∀ x : F.CDHInput, x.secParam = n → (F.encCDHInput x).length ≤ r.maxInputLen → T x ≤ r.time) ∧
    ComputesInControlTimeOn F.encCDHInput encBits T r.tapes r.states fun x =>
      F.encode x.groupParameters <$>
        adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Concrete `PTMLenBudget` time, length, and finite-control predicate for `KeyGuesser`: realized
by one uniform halting fair-coin machine with `k ≤ r.tapes` work tapes and `Nat.card State ≤
r.states` states, halting in at most `r.time` steps on all `(n, transcript)` inputs whose encoded
word length is at most `r.maxInputLen`. -/
@[expose] def WithinDHKeyGuessTime (n : ℕ) (r : PTMLenBudget)
    (adversary : KeyGuesser F.DHTranscript F.DHKey) : Prop :=
  ∃ T : ℕ × F.DHTranscript → ℕ,
    (∀ input : ℕ × F.DHTranscript, input.1 = n →
      (encProd encUnary F.encDHTranscript input).length ≤ r.maxInputLen → T input ≤ r.time) ∧
    ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits T r.tapes r.states
      fun input => F.encDHKey input.2 <$> adversary input.1 input.2

/-- Polynomial `PTMPolyBudget` step-profile and finite-control predicate for `CDHAdversary`,
bounding steps by `r.coeff * (|x| + 1) ^ r.degree`, work tapes by `r.tapes`, and states by
`r.states`. -/
@[expose] def WithinCDHPolyTime (n : ℕ) (r : PTMPolyBudget) (adversary : F.CDHAdversary) : Prop :=
  ∃ T : F.CDHInput → ℕ,
    (∀ x : F.CDHInput, x.secParam = n →
      T x ≤ r.coeff * ((F.encCDHInput x).length + 1) ^ r.degree) ∧
    ComputesInControlTimeOn F.encCDHInput encBits T r.tapes r.states fun x =>
      F.encode x.groupParameters <$>
        adversary x.secParam x.groupParameters x.leftPublic x.rightPublic

/-- Polynomial `PTMPolyBudget` step-profile and finite-control predicate for `KeyGuesser`, bounding
steps by `r.coeff * (|input| + 1) ^ r.degree`, work tapes by `r.tapes`, and states by
`r.states`. -/
@[expose] def WithinDHKeyGuessPolyTime (n : ℕ) (r : PTMPolyBudget)
    (adversary : KeyGuesser F.DHTranscript F.DHKey) : Prop :=
  ∃ T : ℕ × F.DHTranscript → ℕ,
    (∀ input : ℕ × F.DHTranscript, input.1 = n →
      T input ≤ r.coeff * ((encProd encUnary F.encDHTranscript input).length + 1) ^ r.degree) ∧
    ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits T r.tapes r.states
      fun input => F.encDHKey input.2 <$> adversary input.1 input.2

variable {F}

/-- Zero finite-control states rejects every `CDHAdversary` under `WithinCDHTime`. -/
theorem WithinCDHTime.not_within_zero_states {n t L k : ℕ} {adversary : F.CDHAdversary} :
    ¬ F.WithinCDHTime n ⟨t, L, k, 0⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Zero finite-control states rejects every `KeyGuesser` under `WithinDHKeyGuessTime`. -/
theorem WithinDHKeyGuessTime.not_within_zero_states {n t L k : ℕ}
    {adversary : KeyGuesser F.DHTranscript F.DHKey} :
    ¬ F.WithinDHKeyGuessTime n ⟨t, L, k, 0⟩ adversary := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

private theorem computesInControlTimeOn_dhToCDHAdversary
    {adversary : KeyGuesser F.DHTranscript F.DHKey} {T : ℕ × F.DHTranscript → ℕ}
    {tapes states : ℕ}
    (hT : ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits T tapes states
      fun input => F.encDHKey input.2 <$> adversary input.1 input.2) :
    ComputesInControlTimeOn F.encCDHInput encBits
      (fun x : F.CDHInput => T (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩))
      tapes states fun x =>
        F.encode x.groupParameters <$>
          F.dhToCDHAdversary adversary x.secParam x.groupParameters x.leftPublic x.rightPublic := by
  obtain ⟨k, State, hfin, machine, hk, hcard, hm⟩ := hT
  refine ⟨k, State, hfin, machine, hk, hcard, fun x => ?_⟩
  have henckey :
      ⇑(F.encDHKey ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩) = F.encode x.groupParameters :=
    funext fun key => F.encDHKey_apply ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩ key
  rw [F.encCDHInput_eq_encProd_encDHTranscript x]
  simpa only [dhToCDHAdversary, ← henckey] using
    hm (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩)

private theorem computesInControlTimeOn_cdhToDHKeyGuesser {adversary : F.CDHAdversary}
    {T : F.CDHInput → ℕ} {tapes states : ℕ}
    (hT : ComputesInControlTimeOn F.encCDHInput encBits T tapes states fun x =>
      F.encode x.groupParameters <$>
        adversary x.secParam x.groupParameters x.leftPublic x.rightPublic) :
    ComputesInControlTimeOn (encProd encUnary F.encDHTranscript) encBits
      (fun input : ℕ × F.DHTranscript =>
        T ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩)
      tapes states fun input =>
        F.encDHKey input.2 <$> F.cdhToDHKeyGuesser adversary input.1 input.2 := by
  obtain ⟨k, State, hfin, machine, hk, hcard, hm⟩ := hT
  refine ⟨k, State, hfin, machine, hk, hcard, fun input => ?_⟩
  have henckey : ⇑(F.encDHKey input.2) = F.encode input.2.groupParameters :=
    funext fun key => F.encDHKey_apply input.2 key
  rw [F.encProd_encDHTranscript_eq_encCDHInput input]
  simpa only [cdhToDHKeyGuesser, henckey] using
    hm ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩

/-- `dhToCDHAdversary` preserves `WithinCDHTime` with exact zero overhead on `PTMLenBudget`. -/
theorem withinCDHTime_dhToCDHAdversary {n : ℕ} {r : PTMLenBudget}
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (hw : F.WithinDHKeyGuessTime n r adversary) :
    F.WithinCDHTime n r (F.dhToCDHAdversary adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun x => T (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩),
    fun x hsec hlen => hbound _ hsec ?_, computesInControlTimeOn_dhToCDHAdversary hcomp⟩
  simpa only [← F.encCDHInput_eq_encProd_encDHTranscript x] using hlen

/-- `cdhToDHKeyGuesser` preserves `WithinDHKeyGuessTime` with exact zero overhead on
`PTMLenBudget`. -/
theorem withinDHKeyGuessTime_cdhToDHKeyGuesser {n : ℕ} {r : PTMLenBudget}
    {adversary : F.CDHAdversary} (hw : F.WithinCDHTime n r adversary) :
    F.WithinDHKeyGuessTime n r (F.cdhToDHKeyGuesser adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun input => T ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩,
    fun input hsec hlen => hbound _ hsec ?_, computesInControlTimeOn_cdhToDHKeyGuesser hcomp⟩
  simpa only [← F.encProd_encDHTranscript_eq_encCDHInput input] using hlen

/-- `dhToCDHAdversary` preserves `WithinCDHPolyTime` with the exact same `PTMPolyBudget`. -/
theorem withinCDHPolyTime_dhToCDHAdversary {n : ℕ} {r : PTMPolyBudget}
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (hw : F.WithinDHKeyGuessPolyTime n r adversary) :
    F.WithinCDHPolyTime n r (F.dhToCDHAdversary adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun x => T (x.secParam, ⟨x.groupParameters, x.leftPublic, x.rightPublic⟩),
    fun x hsec => ?_, computesInControlTimeOn_dhToCDHAdversary hcomp⟩
  rw [F.encCDHInput_eq_encProd_encDHTranscript x]
  exact hbound _ hsec

/-- `cdhToDHKeyGuesser` preserves `WithinDHKeyGuessPolyTime` with the exact same
`PTMPolyBudget`. -/
theorem withinDHKeyGuessPolyTime_cdhToDHKeyGuesser {n : ℕ} {r : PTMPolyBudget}
    {adversary : F.CDHAdversary} (hw : F.WithinCDHPolyTime n r adversary) :
    F.WithinDHKeyGuessPolyTime n r (F.cdhToDHKeyGuesser adversary) := by
  obtain ⟨T, hbound, hcomp⟩ := hw
  refine ⟨fun input => T ⟨input.1, input.2.groupParameters, input.2.aliceShare, input.2.bobShare⟩,
    fun input hsec => ?_, computesInControlTimeOn_cdhToDHKeyGuesser hcomp⟩
  rw [F.encProd_encDHTranscript_eq_encCDHInput input]
  exact hbound _ hsec

/-- Every uniform `CDHAdversary.IsPPT` adversary satisfies `WithinCDHPolyTime` at a single
constant `PTMPolyBudget` independent of `n`. -/
theorem CDHAdversary.IsPPT.exists_withinCDHPolyTime {adversary : F.CDHAdversary}
    (h : adversary.IsPPT) :
    ∃ r : PTMPolyBudget, ∀ n, F.WithinCDHPolyTime n r adversary := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact ⟨⟨c, d, k, Nat.card State⟩, fun _ =>
    ⟨t₀, fun x _ => hle x, k, State, hfin, machine, le_rfl, le_rfl, hm⟩⟩

/-- Every uniform `KeyGuesser.IsPPT` adversary satisfies `WithinDHKeyGuessPolyTime` at a single
constant `PTMPolyBudget` independent of `n`. -/
theorem KeyGuesser.IsPPT.exists_withinDHKeyGuessPolyTime
    {adversary : KeyGuesser F.DHTranscript F.DHKey}
    (h : adversary.IsPPT F.encDHTranscript F.encDHKey) :
    ∃ r : PTMPolyBudget, ∀ n, F.WithinDHKeyGuessPolyTime n r adversary := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact ⟨⟨c, d, k, Nat.card State⟩, fun _ =>
    ⟨t₀, fun x _ => hle x, k, State, hfin, machine, le_rfl, le_rfl, hm⟩⟩

/-! ### Concrete two-way `Game.SuccWithin` transfers -/

variable (F)

/-- Concrete `PTMLenBudget` CDH security yields concrete `PTMLenBudget` key-guessing security for
ideal-sampling `F.dhKeyExchange setup`. -/
theorem dhKeyExchange_succWithin_of_cdh (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε) :
    Game.SuccWithin (F.dhKeyExchange setup).anonKEGame (F.WithinDHKeyGuessTime) ε := by
  refine (hcdh.of_reduction F.dhToCDHAdversary (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ hw => withinCDHTime_dhToCDHAdversary hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [F.anonKEGame_dhKeyExchange, one_mul, add_zero]

/-- Conversely, concrete `PTMLenBudget` key-guessing security of `F.dhKeyExchange setup` yields
concrete `PTMLenBudget` CDH security. -/
theorem cdh_succWithin_of_dhKeyExchange (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchange setup).anonKEGame (F.WithinDHKeyGuessTime) ε) :
    Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε := by
  refine (hke.of_reduction F.cdhToDHKeyGuesser (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ hw => withinDHKeyGuessTime_cdhToDHKeyGuesser hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [F.cdhGame_eq_anonKEGame_dhKeyExchange, one_mul, add_zero]

/-- **Concrete Diffie–Hellman key-guessing security from CDH:** concrete `(t, L, tapes, states, ε)`
CDH security implies concrete `(t, L, tapes, states, ε + 2 / 2 ^ n)` key-guessing security for the
fair-coin protocol `F.dhKeyExchangeProb setup` ([BonehShoup2023], Section 10.4.2). -/
theorem dhKeyExchangeProb_succWithin_of_cdh (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε) :
    Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessTime)
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hcdh.of_reduction F.dhToCDHAdversary (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinCDHTime_dhToCDHAdversary hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  exact Game.succProbability_le_add_of_advantage_le
    (F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup adversary n)

/-- **Converse concrete reduction:** concrete `(t, L, tapes, states, ε)` key-guessing security for
the fair-coin protocol `F.dhKeyExchangeProb setup` implies concrete `(t, L, tapes, states,
ε + 2 / 2 ^ n)` CDH security. -/
theorem cdh_succWithin_of_dhKeyExchangeProb (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessTime) ε) :
    Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime)
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hke.of_reduction F.cdhToDHKeyGuesser (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinDHKeyGuessTime_cdhToDHKeyGuesser hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  refine Game.succProbability_le_add_of_advantage_le ?_
  rw [Game.advantage_comm]
  exact F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup (F.cdhToDHKeyGuesser adversary) n

/-! ### Polynomial-profile concrete transfers and asymptotic recovery -/

/-- Fair-coin DH concrete `Game.SuccWithin` over `PTMPolyBudget` profiles from CDH. -/
theorem dhKeyExchangeProb_succWithin_poly_of_cdh (setup : ℕ → PMF F.Desc)
    {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHPolyTime) ε) :
    Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessPolyTime)
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hcdh.of_reduction F.dhToCDHAdversary (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinCDHPolyTime_dhToCDHAdversary hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  exact Game.succProbability_le_add_of_advantage_le
    (F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup adversary n)

/-- Fair-coin CDH concrete `Game.SuccWithin` over `PTMPolyBudget` profiles from DH key-guessing
security. -/
theorem cdh_succWithin_poly_of_dhKeyExchangeProb (setup : ℕ → PMF F.Desc)
    {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessPolyTime) ε) :
    Game.SuccWithin (F.cdhGame setup) (F.WithinCDHPolyTime)
      fun n r => ε n r + 2 / 2 ^ n := by
  refine (hke.of_reduction F.cdhToDHKeyGuesser (fun _ r => r) (fun _ _ => 1) (fun n _ => 2 / 2 ^ n)
    (fun _ _ _ hw => withinDHKeyGuessPolyTime_cdhToDHKeyGuesser hw) fun n _ adversary _ => ?_).mono
      fun n r => by simp
  rw [one_mul]
  refine Game.succProbability_le_add_of_advantage_le ?_
  rw [Game.advantage_comm]
  exact F.advantage_anonKEGame_dhKeyExchangeProb_cdhGame_le setup (F.cdhToDHKeyGuesser adversary) n

/-- **Asymptotic recovery for arbitrary setups:** `WithinCDHPolyTime` `Game.SuccWithin` with
constant-profile negligible error (for fixed `(coeff, degree, tapes, states)`) implies asymptotic
`F.CDH setup`. -/
theorem cdh_of_succWithin_poly {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (h : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    F.CDH setup := by
  intro adversary hadv
  obtain ⟨r, hr⟩ := CDHAdversary.IsPPT.exists_withinCDHPolyTime hadv
  exact negligible_of_le (hneg r.coeff r.degree r.tapes r.states) fun n =>
    h n r adversary (hr n)

/-- **Asymptotic recovery for key-guessing security:** `WithinDHKeyGuessPolyTime` `Game.SuccWithin`
with constant-profile negligible error implies `(F.dhKeyExchangeProb setup).AnonKESecure`. -/
theorem anonKESecure_dhKeyExchangeProb_of_succWithin_poly {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (h : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    (F.dhKeyExchangeProb setup).AnonKESecure F.encDHTranscript F.encDHKey := by
  intro adversary hadv
  obtain ⟨r, hr⟩ := KeyGuesser.IsPPT.exists_withinDHKeyGuessPolyTime hadv
  exact negligible_of_le (hneg r.coeff r.degree r.tapes r.states) fun n =>
    h n r adversary (hr n)

/-- **Asymptotic DH key-guessing security from concrete CDH:** concrete `WithinCDHPolyTime`
`Game.SuccWithin` with negligible error implies `(F.dhKeyExchangeProb setup).AnonKESecure` via the
concrete `2 / 2 ^ n` reduction. -/
theorem anonKESecure_dhKeyExchangeProb_of_cdh_succWithin_poly {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (h : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    (F.dhKeyExchangeProb setup).AnonKESecure F.encDHTranscript F.encDHKey := by
  refine anonKESecure_dhKeyExchangeProb_of_succWithin_poly
    (F.dhKeyExchangeProb_succWithin_poly_of_cdh setup h) fun c d k s => ?_
  exact (hneg c d k s).add (negligible_const_div_two_pow 2)

/-- **Asymptotic CDH from concrete DH key-guessing security:** concrete `WithinDHKeyGuessPolyTime`
`Game.SuccWithin` with negligible error implies `F.CDH setup` via the concrete `2 / 2 ^ n`
reduction. -/
theorem cdh_of_dhKeyExchangeProb_succWithin_poly {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (h : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    F.CDH setup := by
  refine cdh_of_succWithin_poly
    (F.cdh_succWithin_poly_of_dhKeyExchangeProb setup h) fun c d k s => ?_
  exact (hneg c d k s).add (negligible_const_div_two_pow 2)

private theorem exists_polyBound_schedule {α : Type*} {encIn : α ↪ List Bool} {t₀ : α → ℕ}
    (ht₀ : PolyBounded (fun a => (encIn a).length) t₀)
    {lenBound : ℕ → ℕ} (hlen : PolynomiallyBounded lenBound) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ (n : ℕ) (a : α), (encIn a).length ≤ lenBound n → t₀ a ≤ T n := by
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  refine ⟨fun n => c * (lenBound n + 1) ^ d,
    (PolynomiallyBounded.const c).mul ((hlen.add (.const 1)).pow d), fun n a ha => ?_⟩
  exact (hle a).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ ha) d))

/-- **Asymptotic CDH recovery from finite-control `PTMLenBudget` bounds:** for any polynomially
bounded length threshold `lenBound`, concrete `Game.SuccWithin` over `F.WithinCDHTime` with
negligible error at `⟨T n, lenBound n, tapes, states⟩` for every polynomially bounded schedule `T`
and constant finite-control bounds `(tapes, states)` implies `F.CDH setup`. -/
theorem cdh_of_succWithin_len {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {lenBound : ℕ → ℕ} (hlen : PolynomiallyBounded lenBound) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (h : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε)
    (hneg : ∀ (T : ℕ → ℕ) (tapes states : ℕ), PolynomiallyBounded T →
      Negligible fun n => ε n ⟨T n, lenBound n, tapes, states⟩) :
    F.CDH setup := by
  intro adversary hadv
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadv
  obtain ⟨T, hT, hle⟩ := exists_polyBound_schedule ht₀ hlen
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact negligible_of_le (hneg T k (Nat.card State) hT) fun n =>
    h n ⟨T n, lenBound n, k, Nat.card State⟩ adversary
      ⟨t₀, fun x _ hx => hle n x hx, k, State, hfin, machine, le_rfl, le_rfl, hm⟩

/-- **Asymptotic DH key-guessing recovery from finite-control `PTMLenBudget` bounds:** for any
polynomially bounded length threshold `lenBound`, concrete `Game.SuccWithin` over
`F.WithinDHKeyGuessTime` with negligible error at `⟨T n, lenBound n, tapes, states⟩` for fixed
`(tapes, states)` implies `(F.dhKeyExchangeProb setup).AnonKESecure`. -/
theorem anonKESecure_dhKeyExchangeProb_of_succWithin_len {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {lenBound : ℕ → ℕ} (hlen : PolynomiallyBounded lenBound)
    {ε : ℕ → PTMLenBudget → ℝ≥0}
    (h : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessTime) ε)
    (hneg : ∀ (T : ℕ → ℕ) (tapes states : ℕ), PolynomiallyBounded T →
      Negligible fun n => ε n ⟨T n, lenBound n, tapes, states⟩) :
    (F.dhKeyExchangeProb setup).AnonKESecure F.encDHTranscript F.encDHKey := by
  intro adversary hadv
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadv
  obtain ⟨T, hT, hle⟩ := exists_polyBound_schedule ht₀ hlen
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  exact negligible_of_le (hneg T k (Nat.card State) hT) fun n =>
    h n ⟨T n, lenBound n, k, Nat.card State⟩ adversary
      ⟨t₀, fun input _ hx => hle n input hx, k, State, hfin, machine, le_rfl, le_rfl, hm⟩

end Cslib.Crypto.PrimeOrderGroupFamily
