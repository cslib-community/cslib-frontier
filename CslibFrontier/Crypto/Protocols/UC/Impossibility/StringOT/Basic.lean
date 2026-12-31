/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Privacy Views and Plain-Model Protocols for `fotFixedLen` Impossibility

Shared foundational definitions and lemmas for
`CslibFrontier.Crypto.Protocols.UC.Impossibility.StringOT`:
1. Receiver privacy (`C = {0}`, `fotFixedLenSenderView`) and sender privacy (`C = {1}`,
   `fotFixedLenSelectedView`) abstractions of `fotFixedLen len`.
2. Uniform `l`-bit string-pair sampler `sampleOTMessages`, simultaneous guessing game
   `plainStringOTGuessGame`, and pre-choice `2 ^ (-len k)` guessing bound
   `succProb_preChoice_fotFixedLen`.
3. Finite-round alternating plain-model string OT schemes `PlainStringOT n` and their UC
   compilation `PlainStringOT.toProtocol` with per-activation call budget `toProtocol_isBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fotFixedLenSenderStep`,
  `Cslib.Crypto.Protocols.UC.fotFixedLenSenderView`,
  `Cslib.Crypto.Protocols.UC.fotFixedLenSelectedView`: `C = {0}` and `C = {1}` privacy views.
* `Cslib.Crypto.Protocols.UC.sampleOTMessages`,
  `Cslib.Crypto.Protocols.UC.stringOTGuessMatch`,
  `Cslib.Crypto.Protocols.UC.plainStringOTGuessGame`: uniform string-pair sampler and guessing
  game.
* `Cslib.Crypto.Protocols.UC.PlainStringOTNetQ`,
  `Cslib.Crypto.Protocols.UC.PlainStringOTNetR`,
  `Cslib.Crypto.Protocols.UC.PlainStringOTSim`,
  `Cslib.Crypto.Protocols.UC.PlainStringOT`: plain-model `n`-exchange alternating string OT
  interface and UC compilation `PlainStringOT.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.corruptRouter_fotFixedLen_isBounded`,
  `Cslib.Crypto.Protocols.UC.fotFixedLenSenderView_isBounded`: zero-call bounds.
* `Cslib.Crypto.Protocols.UC.runFrom_fotFixedLen_corruptSender`,
  `Cslib.Crypto.Protocols.UC.runFrom_fotFixedLen_corruptReceiver`: exact privacy factoring.
* `Cslib.Crypto.Protocols.UC.sampleOTMessages_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProb_plainStringOTGuessGame_of_select`,
  `Cslib.Crypto.Protocols.UC.fotFixedLen_preChoice_step`,
  `Cslib.Crypto.Protocols.UC.succProb_preChoice_fotFixedLen`: `2 ^ (-len k)` guessing bound.
* `Cslib.Crypto.Protocols.UC.PlainStringOT.toProtocol_isBounded`: call-budget preservation.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Section 4.
* R. Canetti, E. Kushilevitz, Y. Lindell, *On the Limitations of Universally Composable Two-Party
  Computation without Set-up Assumptions*, EUROCRYPT 2003.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal ENNReal

/-! ### 1. Privacy abstractions and simultaneous guessing bound for `fotFixedLen` -/

/-- `corruptRouter C ((fotFixedLen len).toProtocol k C)` makes zero oracle calls per activation. -/
theorem corruptRouter_fotFixedLen_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fotFixedLen len).toProtocol κ C)).IsBounded 0 :=
  isBounded_routeCorrupt C (fotFixedLen_isBounded len κ C)

/-- Pure network-port step of `corruptRouter {0} ((fotFixedLen len).toProtocol k {0})` once
receiver `1` has set its choice bit (independent of the choice bit). -/
@[expose] def fotFixedLenSenderStep (l : ℕ)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (st : OTSenderViewState (List Bool)) :
    RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × OTSenderViewState (List Bool) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x with
      | .send msgs =>
        if st.senderMsgs.isNone && msgs.m₀.length == l && msgs.m₁.length == l then
          (.inl none, { st with senderMsgs := some msgs })
        else (.inl none, st)
      | _ => (.inl none, st)
    else (.inl none, st)
  | .inr .query => (.inr (.status ⟨st.senderMsgs.isSome, true, st.delivered, st.aborted⟩), st)
  | .inr .deliver =>
    if st.senderMsgs.isSome && !st.aborted then (.inr .ack, { st with delivered := true })
    else (.inr .ack, st)
  | .inr .abort =>
    if !st.delivered then (.inr .ack, { st with aborted := true }) else (.inr .ack, st)

/-- Choice-bit-independent view of `corruptRouter {0} ((fotFixedLen len).toProtocol k {0})`
matching the exact-width length check `msgLen = l`. -/
@[expose] def fotFixedLenSenderView (l : ℕ) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) where
  State := OTSenderViewState (List Bool)
  init := pure ⟨none, false, false⟩
  handle q st := pure (fotFixedLenSenderStep l q st)

/-- `fotFixedLenSenderView l` makes zero oracle calls per activation. -/
theorem fotFixedLenSenderView_isBounded (l : ℕ) : (fotFixedLenSenderView l).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem handle_corruptRouter_fotFixedLen_corruptSender (len : ℕ → ℕ) (κ : ℕ) (b : Bool)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (st : OTSenderViewState (List Bool)) :
    ((corruptRouter ({0} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {0})).handle
        (.inr q)).run
      { msgLen := len κ,
        ot := { senderMsgs := st.senderMsgs, receiverChoice := some b,
                delivered := st.delivered, aborted := st.aborted } } =
      Prod.map _root_.id (fun st' : OTSenderViewState (List Bool) =>
        ({ msgLen := len κ,
           ot := { senderMsgs := st'.senderMsgs, receiverChoice := some b,
                   delivered := st'.delivered, aborted := st'.aborted } } : FixedLenOTState)) <$>
        ((fotFixedLenSenderView (len κ)).handle q).run st := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · cases x with
      | send msgs =>
        rcases st with ⟨_ | sMsgs, d, ab⟩
        · by_cases h : (msgs.m₀.length == len κ && msgs.m₁.length == len κ) = true <;>
            simp [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
              fotFixedLenInput, fotFixedLenSenderView, fotFixedLenSenderStep,
              Functor.map, StateT.map, StateT.run, h]
        · simp [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
            fotFixedLenInput, fotFixedLenSenderView, fotFixedLenSenderStep,
            Functor.map, StateT.map, StateT.run]
      | choose _ | query =>
        rcases st with ⟨_ | sMsgs, _ | _, _ | _⟩ <;>
          simp [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
            fotFixedLenInput, fotFixedLenSenderView, fotFixedLenSenderStep,
            Functor.map, StateT.map, StateT.run]
    · simp only [corruptRouter, routeNet, fotFixedLenSenderView, fotFixedLenSenderStep,
        StateT.run, Finset.mem_singleton]
      rfl
  · cases bq <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;>
      simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
        fotFixedLenBackdoor, fotFixedLenSenderView, fotFixedLenSenderStep, StateT.run,
        OTState.status, Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.false_and, ↓reduceIte, ProbOracleComp.sample_pure] <;> rfl

/-- **Receiver privacy of `fotFixedLen len` (`C = {0}`):** once receiver `1` submits `b`, every
network program against `corruptRouter {0} ((fotFixedLen len).toProtocol k {0})` factors through
`fotFixedLenSenderView (len k)`, independent of `b`. -/
theorem runFrom_fotFixedLen_corruptSender {α : Type} (len : ℕ → ℕ) (κ : ℕ) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α)
    (st : OTSenderViewState (List Bool)) :
    (corruptRouter ({0} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {0})).runFrom
      (liftNet program)
      { msgLen := len κ,
        ot := { senderMsgs := st.senderMsgs, receiverChoice := some b,
                delivered := st.delivered, aborted := st.aborted } } =
      Prod.map _root_.id (fun st' : OTSenderViewState (List Bool) =>
        ({ msgLen := len κ,
           ot := { senderMsgs := st'.senderMsgs, receiverChoice := some b,
                   delivered := st'.delivered, aborted := st'.aborted } } : FixedLenOTState)) <$>
        (fotFixedLenSenderView (len κ)).runFrom program st :=
  runFrom_liftNet_map_state
    (corruptRouter ({0} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {0}))
    (fotFixedLenSenderView (len κ))
    (fun st' => { msgLen := len κ,
                  ot := { senderMsgs := st'.senderMsgs, receiverChoice := some b,
                          delivered := st'.delivered, aborted := st'.aborted } })
    (handle_corruptRouter_fotFixedLen_corruptSender len κ b) program st

/-- Unselected-string-independent view of `corruptRouter {1} ((fotFixedLen len).toProtocol k {1})`
once `senderMsgs = some msgs` and `receiverChoice = some b` are fixed. -/
@[expose] def fotFixedLenSelectedView (mSelected : List Bool) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) where
  State := OTSelectedViewState
  init := pure ⟨false, false⟩
  handle q st :=
    pure <| match q with
      | .inl (i, x) =>
        if i = 1 then
          match x with
          | .query =>
            let out := if st.aborted then some .aborted
              else if st.delivered then some (.delivered mSelected) else none
            (.inl out, st)
          | _ => (.inl none, st)
        else (.inl none, st)
      | .inr .query => (.inr (.status ⟨true, true, st.delivered, st.aborted⟩), st)
      | .inr .deliver =>
        if !st.aborted then (.inr .ack, { st with delivered := true }) else (.inr .ack, st)
      | .inr .abort =>
        if !st.delivered then (.inr .ack, { st with aborted := true }) else (.inr .ack, st)

private theorem handle_corruptRouter_fotFixedLen_corruptReceiver (len : ℕ → ℕ) (κ : ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (st : OTSelectedViewState) :
    ((corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})).handle
        (.inr q)).run
      { msgLen := len κ,
        ot := { senderMsgs := some msgs, receiverChoice := some b,
                delivered := st.delivered, aborted := st.aborted } } =
      Prod.map _root_.id (fun st' : OTSelectedViewState =>
        ({ msgLen := len κ,
           ot := { senderMsgs := some msgs, receiverChoice := some b,
                   delivered := st'.delivered, aborted := st'.aborted } } : FixedLenOTState)) <$>
        ((fotFixedLenSelectedView (msgs.select b)).handle q).run st := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · simp only [corruptRouter, routeNet, fotFixedLenSelectedView, StateT.run,
        Finset.mem_singleton]
      rfl
    · cases x <;> rcases st with ⟨_ | _, _ | _⟩ <;>
        simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
          fotFixedLenInput, fotFixedLenSelectedView, StateT.run, OTState.receiverOutput,
          Finset.mem_singleton, Fin.isValue, ↓reduceIte, ProbOracleComp.sample_pure] <;> rfl
  · cases bq <;> rcases st with ⟨_ | _, _ | _⟩ <;>
      simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fotFixedLen,
        fotFixedLenBackdoor, fotFixedLenSelectedView, StateT.run,
        Bool.not_false, Bool.not_true, ↓reduceIte, ProbOracleComp.sample_pure] <;> rfl

/-- **Sender privacy of `fotFixedLen len` (`C = {1}`):** once `senderMsgs = some msgs` and
`receiverChoice = some b` are fixed, every network program factors through
`fotFixedLenSelectedView (msgs.select b)`, independent of `msgs.select (!b)`. -/
theorem runFrom_fotFixedLen_corruptReceiver {α : Type} (len : ℕ → ℕ) (κ : ℕ)
    (msgs : OTMessages (List Bool)) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α)
    (st : OTSelectedViewState) :
    (corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})).runFrom
      (liftNet program)
      { msgLen := len κ,
        ot := { senderMsgs := some msgs, receiverChoice := some b,
                delivered := st.delivered, aborted := st.aborted } } =
      Prod.map _root_.id (fun st' : OTSelectedViewState =>
        ({ msgLen := len κ,
           ot := { senderMsgs := some msgs, receiverChoice := some b,
                   delivered := st'.delivered, aborted := st'.aborted } } : FixedLenOTState)) <$>
        (fotFixedLenSelectedView (msgs.select b)).runFrom program st :=
  runFrom_liftNet_map_state
    (corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1}))
    (fotFixedLenSelectedView (msgs.select b))
    (fun st' => { msgLen := len κ,
                  ot := { senderMsgs := some msgs, receiverChoice := some b,
                          delivered := st'.delivered, aborted := st'.aborted } })
    (handle_corruptRouter_fotFixedLen_corruptReceiver len κ msgs b) program st

/-- Single-draw uniform sampler of two independent `l`-bit strings `(m0, m1)`. -/
@[expose] def sampleOTMessages (l : ℕ) : ProbComp (OTMessages (List Bool)) := do
  let m₀ ← BitString.uniformBits l
  let m₁ ← BitString.uniformBits l
  return ⟨m₀, m₁⟩

/-- `sampleOTMessages l` makes at most `2` uniform draws for every `l`. -/
theorem sampleOTMessages_isQueryBounded (l : ℕ) : (sampleOTMessages l).IsQueryBounded 2 :=
  (BitString.uniformBits_isQueryBounded l).bind fun _ =>
    (BitString.uniformBits_isQueryBounded l).bind_pure

/-- Match a candidate string pair against `(m0, m1)`. -/
@[expose] def stringOTGuessMatch (m₀ m₁ : List Bool) : Option (OTMessages (List Bool)) → Bool
  | some msgs => decide (msgs.m₀ = m₀ ∧ msgs.m₁ = m₁)
  | none => false

/-- Simultaneous guessing game for two independent uniform `l`-bit strings `(m0, m1)`. -/
@[expose] noncomputable def plainStringOTGuessGame {α : Type} (l : ℕ)
    (run : List Bool → List Bool → PMF α)
    (evalRes : α → ProbComp (Option (OTMessages (List Bool)))) : Game :=
  (BitString.uniformList l).bind fun m₀ =>
    (BitString.uniformList l).bind fun m₁ =>
      (run m₀ m₁).bind fun a =>
        (evalRes a).eval.bind fun res => PMF.pure (stringOTGuessMatch m₀ m₁ res)

private theorem stringOTGuess_step {α : Type} (l : ℕ) (view : List Bool → PMF α)
    (evalRes : α → ProbComp (Option (OTMessages (List Bool))))
    (matchFn : List Bool → List Bool → Option (OTMessages (List Bool)) → Bool)
    (hb : ∀ s res,
      ((BitString.uniformList l).bind fun u => PMF.pure (matchFn s u res)) true ≤
        (1 : ℝ≥0∞) / 2 ^ l) :
    ((BitString.uniformList l).bind fun s => (BitString.uniformList l).bind fun u =>
      (view s).bind fun a => (evalRes a).eval.bind fun res =>
        PMF.pure (matchFn s u res)) true ≤ (1 : ℝ≥0∞) / 2 ^ l := by
  have h1 (s : List Bool) (a : α) :
      ((BitString.uniformList l).bind fun u =>
        (evalRes a).eval.bind fun res => PMF.pure (matchFn s u res)) true ≤
        (1 : ℝ≥0∞) / 2 ^ l := by
    rw [PMF.bind_comm (BitString.uniformList l), PMF.bind_apply]
    refine (tsum_le_tsum fun res => mul_le_mul_of_nonneg_left (hb s res) bot_le).trans_eq ?_
    simp only [ENNReal.tsum_mul_right, (evalRes a).eval.tsum_coe, one_mul]
  have h2 (s : List Bool) :
      ((BitString.uniformList l).bind fun u => (view s).bind fun a =>
        (evalRes a).eval.bind fun res => PMF.pure (matchFn s u res)) true ≤
        (1 : ℝ≥0∞) / 2 ^ l := by
    rw [PMF.bind_comm (BitString.uniformList l) (view s), PMF.bind_apply]
    refine (tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h1 s a) bot_le).trans_eq ?_
    simp only [ENNReal.tsum_mul_right, (view s).tsum_coe, one_mul]
  rw [PMF.bind_apply]
  refine (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left (h2 s) bot_le).trans_eq ?_
  simp only [ENNReal.tsum_mul_right, (BitString.uniformList l).tsum_coe, one_mul]

/-- Guessing both uniform `l`-bit strings from a view depending only on `if b then m1 else m0`
succeeds with probability at most `2 ^ (-l)`. -/
theorem succProb_plainStringOTGuessGame_of_select {α : Type} (l : ℕ) (b : Bool)
    (view : List Bool → PMF α) (evalRes : α → ProbComp (Option (OTMessages (List Bool)))) :
    Game.succProbability
      (plainStringOTGuessGame l (fun m₀ m₁ => view (if b then m₁ else m₀)) evalRes) ≤
      (2⁻¹ : ℝ≥0) ^ l := by
  have hm (g : List Bool) :
      ((BitString.uniformList l).bind fun u => PMF.pure (decide (g = u))) true ≤
        (1 : ℝ≥0∞) / 2 ^ l := by
    rw [PMF.bind_apply, tsum_eq_single g]
    · simp only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
      exact BitString.uniformList_apply_le l g
    · intro u hu
      simp only [decide_eq_false (Ne.symm hu), PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        mul_zero]
  have hle : (plainStringOTGuessGame l (fun m₀ m₁ => view (if b then m₁ else m₀)) evalRes) true ≤
      (1 : ℝ≥0∞) / 2 ^ l := by
    cases b
    · refine stringOTGuess_step l view evalRes stringOTGuessMatch fun s res => ?_
      rcases res with _ | ⟨g₀, g₁⟩; · simp [stringOTGuessMatch]
      by_cases h0 : g₀ = s
      · simpa only [stringOTGuessMatch, h0, true_and] using hm g₁
      · simp [stringOTGuessMatch, h0]
    · rw [plainStringOTGuessGame, PMF.bind_comm (BitString.uniformList l) (BitString.uniformList l)]
      refine stringOTGuess_step l view evalRes (fun s u => stringOTGuessMatch u s) fun s res => ?_
      rcases res with _ | ⟨g₀, g₁⟩; · simp [stringOTGuessMatch]
      by_cases h1 : g₁ = s
      · simpa only [stringOTGuessMatch, h1, and_true] using hm g₀
      · simp [stringOTGuessMatch, h1]
  rw [show (1 : ℝ≥0∞) / 2 ^ l = ((2⁻¹ : ℝ≥0) ^ l : ℝ≥0∞) by
    simp [ENNReal.inv_pow, one_div]] at hle
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Every pre-choice network query against `corruptRouter {1} ((fotFixedLen len).toProtocol k {1})`
either steps identically across all `(m0, m1)` or submits receiver choice bit `b`. -/
theorem fotFixedLen_preChoice_step (len : ℕ → ℕ) (κ : ℕ) (ab : Bool)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (∃ (rep : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) (ab' : Bool),
      ∀ m₀ m₁ : List Bool,
        ((corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})).handle
            (.inr q)).run
          { msgLen := len κ,
            ot := { senderMsgs := some ⟨m₀, m₁⟩, receiverChoice := none,
                    delivered := false, aborted := ab } } =
          pure (rep, { msgLen := len κ,
                       ot := { senderMsgs := some ⟨m₀, m₁⟩, receiverChoice := none,
                               delivered := false, aborted := ab' } })) ∨
    ∃ b : Bool, q = .inl (1, .choose b) := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · exact Or.inl ⟨.inl none, ab, fun _ _ => rfl⟩
    · cases x with
      | send _ => exact Or.inl ⟨.inl none, ab, fun _ _ => rfl⟩
      | query =>
        exact Or.inl ⟨.inl (if ab then some .aborted else none), ab,
          fun _ _ => by cases ab <;> rfl⟩
      | choose b => exact Or.inr ⟨b, rfl⟩
  · cases bq
    · exact Or.inl ⟨.inr (.status ⟨true, false, false, ab⟩), ab, fun _ _ => rfl⟩
    · exact Or.inl ⟨.inr .ack, ab, fun _ _ => rfl⟩
    · exact Or.inl ⟨.inr .ack, true, fun _ _ => rfl⟩

/-- **Pre-choice string-OT guessing bound:** starting from `senderMsgs = some <m0, m1>` with
`receiverChoice = none` and `delivered = false`, any network program against
`corruptRouter {1} ((fotFixedLen len).toProtocol k {1})` recovers both uniform `len k`-bit strings
with probability at most `(2^-1 : R>=0) ^ (len k)`. -/
theorem succProb_preChoice_fotFixedLen {α : Type} (len : ℕ → ℕ) (κ : ℕ) (ab : Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α)
    (evalRes : α → ProbComp (Option (OTMessages (List Bool)))) :
    Game.succProbability (plainStringOTGuessGame (len κ)
      (fun m₀ m₁ => (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})).runFrom
          (liftNet prog)
          { msgLen := len κ,
            ot := { senderMsgs := some ⟨m₀, m₁⟩, receiverChoice := none,
                    delivered := false, aborted := ab } })).eval)
      evalRes) ≤ (2⁻¹ : ℝ≥0) ^ (len κ) := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fotFixedLen len).toProtocol κ {1})
  let mkS (m₀ m₁ : List Bool) (ab' : Bool) : F.State :=
    { msgLen := len κ,
      ot := { senderMsgs := some ⟨m₀, m₁⟩, receiverChoice := none,
              delivered := false, aborted := ab' } }
  change Game.succProbability (plainStringOTGuessGame (len κ) (fun m₀ m₁ => (Prod.fst <$>
    Machine.closeProgram (F.runFrom (liftNet prog) (mkS m₀ m₁ ab))).eval) evalRes) ≤ _
  induction prog using OracleComp.induction generalizing ab with
  | pure a =>
    have hp (m₀ m₁ : List Bool) : (Prod.fst <$> Machine.closeProgram
        (F.runFrom (liftNet (pure a)) (mkS m₀ m₁ ab))).eval = PMF.pure a := by uc_norm [liftNet]
    simp_rw [hp]
    exact succProb_plainStringOTGuessGame_of_select (len κ) false (fun _ => PMF.pure a) evalRes
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · have hc (m₀ m₁ : List Bool) : (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet
          (OracleComp.query (spec := probOracleSpec _) (.inl k) >>= cont)) (mkS m₀ m₁ ab))).eval =
          (ProbComp.unifFin k).eval.bind fun c => (Prod.fst <$> Machine.closeProgram
            (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval := by
        change (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) (mkS m₀ m₁ ab))).eval = _
        uc_norm [liftNet]
      simp_rw [hc]
      rw [show plainStringOTGuessGame (len κ) (fun m₀ m₁ => (ProbComp.unifFin k).eval.bind fun c =>
            (Prod.fst <$> Machine.closeProgram
              (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval) evalRes =
          (ProbComp.unifFin k).eval.bind fun c => plainStringOTGuessGame (len κ) (fun m₀ m₁ =>
            (Prod.fst <$> Machine.closeProgram
              (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval) evalRes from by
        simp only [plainStringOTGuessGame]; pmf_swap]
      exact Game.succProbability_bind_le_of_support _ _ fun c _ => ih c ab
    · rcases fotFixedLen_preChoice_step len κ ab q with ⟨rep, ab', hs⟩ | ⟨b, rfl⟩
      · have hr (m₀ m₁ : List Bool) : F.runFrom (liftNet (OracleComp.query
            (spec := probOracleSpec _) (.inr q))) (mkS m₀ m₁ ab) = pure (rep, mkS m₀ m₁ ab') := by
          erw [liftNet, Machine.liftRightProgram_query]
          exact (Machine.runFrom_query F (.inr q) (mkS m₀ m₁ ab)).trans (hs m₀ m₁)
        simpa only [fun m₀ m₁ => runFrom_liftNet_bind_of_pure F cont (hr m₀ m₁)] using ih rep ab'
      · refine le_trans (le_of_eq (congrArg
          (fun r => Game.succProbability (plainStringOTGuessGame (len κ) r evalRes))
          (funext fun m₀ => funext fun m₁ => ?_)))
          (succProb_plainStringOTGuessGame_of_select (len κ) b (fun s => (Prod.fst <$>
            Machine.closeProgram ((fotFixedLenSelectedView s).runFrom (cont (.inl none))
              ⟨false, ab⟩)).eval) evalRes)
        change (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet
          (ProbOracleComp.query (.inl (1, .choose b)) >>= cont)) (mkS m₀ m₁ ab))).eval = _
        have hs : (F.handle (.inr (.inl (1, .choose b)))).run (mkS m₀ m₁ ab) =
            pure (.inl none, ({ msgLen := len κ,
                                ot := { senderMsgs := some ⟨m₀, m₁⟩, receiverChoice := some b,
                                        delivered := false, aborted := ab } } :
              FixedLenOTState)) := rfl
        uc_norm [liftNet, hs]
        dsimp only [F]
        erw [runFrom_fotFixedLen_corruptReceiver len κ ⟨m₀, m₁⟩ b (cont (.inl none)) ⟨false, ab⟩]
        cases b <;> uc_norm

/-! ### 2. Plain-model finite-round interactive string OT schemes -/

/-- Network queries for a plain-model `n`-exchange alternating string OT protocol. -/
inductive PlainStringOTNetQ (n : ℕ) (InitMsg RMsg SMsg : Type) : Type
  | readInit
  | deliverInit (m : InitMsg)
  | readRecv (j : Fin n)
  | deliverRecv (j : Fin n) (r : RMsg)
  | readSender (j : Fin n)
  | deliverSender (j : Fin n) (m : SMsg)
  deriving DecidableEq, Repr

/-- Network replies for a plain-model `n`-exchange alternating string OT protocol. -/
inductive PlainStringOTNetR (InitMsg RMsg SMsg : Type) : Type
  | initMsg (m : Option InitMsg)
  | recvMsg (r : Option RMsg)
  | senderMsg (m : Option SMsg)
  | ack
  deriving DecidableEq, Repr

/-- Dummy-adversary simulator facing `fotFixedLen` for a `PlainStringOT n` protocol. -/
abbrev PlainStringOTSim (n : ℕ) (InitMsg RMsg SMsg : Type) : Type 1 :=
  ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
    (RoutedNetQ 2 (OTInput (List Bool)) (PlainStringOTNetQ n InitMsg RMsg SMsg))
    (RoutedNetR (OTOutput (List Bool)) (PlainStringOTNetR InitMsg RMsg SMsg))

/-- Plain-model two-party 1-out-of-2 string OT scheme with initial sender message `InitMsg` and
`n` alternating receiver-then-sender exchanges (`n = 0`: 1-message sender-to-receiver OT;
`n = 1, InitMsg = Unit`: 2-message receiver-then-sender OT; `n = 1`: 3-message OT). -/
structure PlainStringOT (n : ℕ) (SState RState InitMsg RMsg SMsg : Type) : Type where
  /-- Sender initialization producing the initial message and sender state. -/
  sendInit : ℕ → OTMessages (List Bool) → ProbComp (InitMsg × SState)
  /-- Receiver message step for exchange `j : Fin n`. -/
  recvStep : ℕ → Bool → Fin n → Option RState → (InitMsg ⊕ SMsg) → ProbComp (RMsg × RState)
  /-- Sender reply step for exchange `j : Fin n`. -/
  sendStep : ℕ → Fin n → SState → RMsg → ProbComp (SMsg × SState)
  /-- Receiver final output computation after receiving the last sender message. -/
  recvOut : ℕ → Bool → Option RState → (InitMsg ⊕ SMsg) → ProbComp (List Bool)

namespace PlainStringOT

variable {n : ℕ} {SState RState InitMsg RMsg SMsg : Type}

/-- Local state of a compiled `PlainStringOT` protocol (independent sender and receiver fields). -/
structure State (SState RState InitMsg RMsg SMsg : Type) : Type where
  /-- Initial message posted by honest sender `0`. -/
  senderInit : Option InitMsg := none
  /-- Honest sender `0`'s current local state. -/
  senderSt : Option SState := none
  /-- Number of completed sender reply steps (`0 .. n`). -/
  senderRound : ℕ := 0
  /-- Latest sender reply message posted by honest sender `0`. -/
  senderOut : Option SMsg := none
  /-- Choice bit submitted by honest receiver `1`. -/
  recvChoice : Option Bool := none
  /-- Honest receiver `1`'s current local state. -/
  recvSt : Option RState := none
  /-- Receiver phase (`0` waiting for init, `j + 1` sent `r_j`, `n + 1` finished). -/
  recvRound : ℕ := 0
  /-- Latest receiver message posted by honest receiver `1`. -/
  recvPending : Option RMsg := none
  /-- Output recovered by honest receiver `1`. -/
  recvOut : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Standalone honest execution loop for `k` remaining exchanges starting at round `j`. -/
@[expose] def runHonestRounds (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ : ℕ) (b : Bool) :
    (k j : ℕ) → j + k = n → SState → Option RState → (InitMsg ⊕ SMsg) → ProbComp (List Bool)
  | 0, _, _, _, stR, msg => scheme.recvOut κ b stR msg
  | k + 1, j, hjk, stS, stR, msg => do
    let rj : Fin n := ⟨j, by omega⟩
    let (r, stR') ← scheme.recvStep κ b rj stR msg
    let (sm, stS') ← scheme.sendStep κ rj stS r
    scheme.runHonestRounds κ b k (j + 1) (by omega) stS' (some stR') (.inr sm)

/-- Tail form of `runHonestRounds` starting after receiver `1` emits `r` in round `j`. -/
@[expose] def runHonestTail (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ : ℕ) (b : Bool) :
    (k j : ℕ) → j + k + 1 = n → SState → RMsg → RState → ProbComp (List Bool)
  | 0, j, hjk, stS, r, stR =>
    scheme.sendStep κ ⟨j, by omega⟩ stS r >>= fun sm =>
      scheme.recvOut κ b (some stR) (.inr sm.1)
  | k + 1, j, hjk, stS, r, stR =>
    scheme.sendStep κ ⟨j, by omega⟩ stS r >>= fun sm =>
      scheme.recvStep κ b ⟨j + 1, by omega⟩ (some stR) (.inr sm.1) >>= fun rs' =>
        scheme.runHonestTail κ b k (j + 1) (by omega) sm.2 rs'.1 rs'.2

/-- `runHonestRounds` for `k + 1` remaining rounds factors through `runHonestTail`. -/
theorem runHonestRounds_succ_eq_tail (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ : ℕ) (b : Bool) (k j : ℕ) (hjk : j + (k + 1) = n)
    (stS : SState) (stR : Option RState) (msg : InitMsg ⊕ SMsg) :
    scheme.runHonestRounds κ b (k + 1) j hjk stS stR msg =
      scheme.recvStep κ b ⟨j, by omega⟩ stR msg >>= fun rs =>
        scheme.runHonestTail κ b k j (by omega) stS rs.1 rs.2 := by
  induction k generalizing j stS stR msg with
  | zero => rfl
  | succ k ih =>
    simp only [runHonestRounds, runHonestTail]
    refine bind_congr fun ⟨r, stR'⟩ => bind_congr fun ⟨sm, stS'⟩ => ?_
    exact ih (j + 1) (by omega) stS' (some stR') (.inr sm)

/-- Standalone honest completeness experiment on uniform `len k`-bit strings and choice bit `b`. -/
@[expose] noncomputable def acceptGame (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (len : ℕ → ℕ) (κ : ℕ) (b : Bool) : Game :=
  ProbComp.eval do
    let msgs ← sampleOTMessages (len κ)
    let (m, stS) ← scheme.sendInit κ msgs
    let out ← scheme.runHonestRounds κ b n 0 (Nat.zero_add n) stS none (.inl m)
    return decide (out = msgs.select b)

/-- Probability that an honest receiver recovers `msgs.select b` on uniform `len k`-bit strings. -/
@[expose] noncomputable def acceptProb (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (len : ℕ → ℕ) (κ : ℕ) (b : Bool) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGame len κ b)

/-- Perfect completeness for length schedule `len`. -/
@[expose] def PerfectlyComplete (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (len : ℕ → ℕ) : Prop :=
  ∀ κ b, scheme.acceptProb len κ b = 1

/-- Receiver-side delivery transition after verifying admission conditions. -/
@[expose] def deliverToReceiver (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ : ℕ) (b : Bool) (nextRound : ℕ) (msg : InitMsg ⊕ SMsg)
    (s : State SState RState InitMsg RMsg SMsg) :
    ProbOracleComp OracleSpec.empty
      (PlainStringOTNetR InitMsg RMsg SMsg × State SState RState InitMsg RMsg SMsg) :=
  if h : nextRound < n then
    ProbOracleComp.sample (scheme.recvStep κ b ⟨nextRound, h⟩ s.recvSt msg) >>= fun rs =>
      pure (.ack, { s with recvPending := some rs.1, recvSt := some rs.2,
                           recvRound := nextRound + 1 })
  else
    ProbOracleComp.sample (scheme.recvOut κ b s.recvSt msg) >>= fun out =>
      pure (.ack, { s with recvOut := some out, recvRound := nextRound + 1 })

/-- Party-port handler of `PlainStringOT.toProtocol`. -/
@[expose] def handleParty (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput (List Bool))
    (s : State SState RState InitMsg RMsg SMsg) :
    ProbOracleComp OracleSpec.empty
      (Option (OTOutput (List Bool)) × State SState RState InitMsg RMsg SMsg) :=
  if i = 0 then
    if (0 : Fin 2) ∈ C then pure (none, s)
    else match x, s.senderInit with
      | .send msgs, none =>
        if msgs.m₀.length == len κ && msgs.m₁.length == len κ then
          ProbOracleComp.sample (scheme.sendInit κ msgs) >>= fun ms =>
            pure (none, { s with senderInit := some ms.1, senderSt := some ms.2,
                                 senderRound := 0, senderOut := none })
        else pure (none, s)
      | _, _ => pure (none, s)
  else
    if (1 : Fin 2) ∈ C then pure (none, s)
    else match x with
      | .choose b =>
        if s.recvChoice.isNone then pure (none, { s with recvChoice := some b }) else pure (none, s)
      | .query => pure (s.recvOut.map .delivered, s)
      | _ => pure (none, s)

/-- Network-port handler of `PlainStringOT.toProtocol` with independent sender/receiver state. -/
@[expose] def handleNet [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ : ℕ) (C : Finset (Fin 2)) (q : PlainStringOTNetQ n InitMsg RMsg SMsg)
    (s : State SState RState InitMsg RMsg SMsg) :
    ProbOracleComp OracleSpec.empty
      (PlainStringOTNetR InitMsg RMsg SMsg × State SState RState InitMsg RMsg SMsg) :=
  match q with
  | .readInit => pure (.initMsg s.senderInit, s)
  | .deliverInit m =>
    match s.recvChoice, s.recvOut with
    | some b, none =>
      if s.recvRound == 0 && ((0 : Fin 2) ∈ C || s.senderInit == some m) then
        scheme.deliverToReceiver κ b 0 (.inl m) s
      else pure (.ack, s)
    | _, _ => pure (.ack, s)
  | .readRecv j => pure (.recvMsg (if s.recvRound = j.val + 1 then s.recvPending else none), s)
  | .deliverRecv j r =>
    if (0 : Fin 2) ∈ C then pure (.ack, s)
    else match s.senderSt with
      | some stS =>
        if s.senderRound == j.val &&
            ((1 : Fin 2) ∈ C || (s.recvRound == j.val + 1 && s.recvPending == some r)) then
          ProbOracleComp.sample (scheme.sendStep κ j stS r) >>= fun ms =>
            pure (.ack, { s with senderOut := some ms.1, senderSt := some ms.2,
                                 senderRound := j.val + 1 })
        else pure (.ack, s)
      | none => pure (.ack, s)
  | .readSender j => pure (.senderMsg (if s.senderRound = j.val + 1 then s.senderOut else none), s)
  | .deliverSender j m =>
    match s.recvChoice, s.recvOut with
    | some b, none =>
      if s.recvRound == j.val + 1 &&
          ((0 : Fin 2) ∈ C || (s.senderRound == j.val + 1 && s.senderOut == some m)) then
        scheme.deliverToReceiver κ b (j.val + 1) (.inr m) s
      else pure (.ack, s)
    | _, _ => pure (.ack, s)

/-- Compile a `PlainStringOT` scheme into a plain-model UC `Protocol` matching `fotFixedLen`. -/
@[expose] def toProtocol [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg) (len : ℕ → ℕ) :
    Protocol 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (PlainStringOTNetQ n InitMsg RMsg SMsg) (PlainStringOTNetR InitMsg RMsg SMsg) :=
  fun κ C => {
    State := State SState RState InitMsg RMsg SMsg
    init := pure {}
    handle q s :=
      match q with
      | .inl (i, x) => scheme.handleParty len κ C i x s
      | .inr netQ => scheme.handleNet κ C netQ s }

/-- Sender-side call bound `pS` for `sendInit` and `sendStep` at security parameter `k`. -/
structure SenderBoundedAt (scheme : PlainStringOT n SState RState InitMsg RMsg SMsg)
    (κ pS : ℕ) : Prop where
  /-- Every `sendInit` call makes at most `pS` calls. -/
  sendInit : ∀ msgs, (scheme.sendInit κ msgs).IsQueryBounded pS
  /-- Every `sendStep` call makes at most `pS` calls. -/
  sendStep : ∀ j stS r, (scheme.sendStep κ j stS r).IsQueryBounded pS

/-- Pointwise per-activation call budget `max pS pR` for `scheme.toProtocol len k C`. -/
theorem toProtocol_isBounded [DecidableEq InitMsg] [DecidableEq RMsg] [DecidableEq SMsg]
    {scheme : PlainStringOT n SState RState InitMsg RMsg SMsg}
    {len : ℕ → ℕ} {κ pS pR : ℕ}
    (hS : scheme.SenderBoundedAt κ pS)
    (hRS : ∀ b j stR msg, (scheme.recvStep κ b j stR msg).IsQueryBounded pR)
    (hRO : ∀ b stR msg, (scheme.recvOut κ b stR msg).IsQueryBounded pR)
    (C : Finset (Fin 2)) :
    (scheme.toProtocol len κ C).IsBounded (max pS pR) := by
  have hdel (b : Bool) (nr : ℕ) (msg : InitMsg ⊕ SMsg)
      (s : State SState RState InitMsg RMsg SMsg) :
      OracleComp.IsQueryBounded (scheme.deliverToReceiver κ b nr msg s) (max pS pR) := by
    unfold deliverToReceiver
    split_ifs
    · exact ((Machine.isQueryBounded_sample (hRS b _ s.recvSt msg)).bind_pure).mono
        (le_max_right pS pR)
    · exact ((Machine.isQueryBounded_sample (hRO b s.recvSt msg)).bind_pure).mono
        (le_max_right pS pR)
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · dsimp only [toProtocol, handleParty, StateT.run]
    fin_cases i
    · change OracleComp.IsQueryBounded (if (0 : Fin 2) = 0 then _ else _) _
      rw [ite_eq_left rfl]
      split_ifs
      · exact .pure _ _
      · rcases x with msgs | _ | _ <;> rcases s.senderInit with _ | _ <;> try exact .pure _ _
        dsimp only
        split_ifs
        · exact ((Machine.isQueryBounded_sample (hS.sendInit msgs)).bind_pure).mono
            (le_max_left pS pR)
        · exact .pure _ _
    · change OracleComp.IsQueryBounded (if (1 : Fin 2) = 0 then _ else _) _
      rw [ite_eq_right (by decide)]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact .pure _ _
      · simp only [h1, ↓reduceIte]
        cases x <;> dsimp only
        · exact .pure _ _
        · split_ifs <;> exact .pure _ _
        · exact .pure _ _
  · dsimp only [toProtocol, handleNet, StateT.run]
    cases netQ with
    | readInit | readRecv _ | readSender _ => exact .pure _ _
    | deliverInit m | deliverSender _ m =>
      rcases s.recvChoice with _ | b <;> rcases s.recvOut with _ | _ <;> try exact .pure _ _
      dsimp only
      split_ifs
      · exact hdel b _ _ s
      · exact .pure _ _
    | deliverRecv j r =>
      split_ifs
      · exact .pure _ _
      · rcases s.senderSt with _ | stS
        · exact .pure _ _
        · dsimp only
          split_ifs
          · exact ((Machine.isQueryBounded_sample (hS.sendStep j stS r)).bind_pure).mono
              (le_max_left pS pR)
          · exact .pure _ _

end PlainStringOT

end Cslib.Crypto.Protocols.UC
