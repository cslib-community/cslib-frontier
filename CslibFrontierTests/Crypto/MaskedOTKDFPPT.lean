/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.KDF
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for the uniform strict-PPT certificates of `MaskedOT/KDF.lean`

A client of `CslibFrontier.Crypto.Protocols.MPC.MaskedOT.KDF` under ordinary module encapsulation,
checking:

* `MaskedOTChallengeChoice.coalition` and `coalition_eq_receiver_iff` on all four coalition
  combinations (`∅`, `{0}`, `{1}`, `{0, 1}`).
* `maskedOTReceiverViewWords` on `maskedOTReceiverView` and `encMaskedOTReceiverGuessInput` field
  certificates under ordinary imports.
* `isPPT_maskedOTReceiverToKDFDistinguisher` on a concrete `primeFields` instance whose
  distinguisher inspects the encoded receiver view and output words.
* `isPPT_roundEnvToKDFDistinguisher` on a concrete two-stage `MaskedOTRoundEnv` exercising both the
  decided (`.inl`) and receiver-challenge (`.inr`, `{1}`) branches, plus a non-receiver coalition
  (`{0}`) guard check returning `pure false`.
* Non-vacuous application of `SecureKDF.negligible_kdfMaskedOT_receiver_ideal` and
  `SecureKDF.negligible_roundGame_kdfMaskedOT_ideal` for arbitrary `PrimeOrderGroupFamily`,
  including a growing key length `msgLen n` on `(setup n).support`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MaskedOTKDFPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-! ### Coalition flag boundaries -/

private def mkChoice (cs cr : Bool) (st : List Bool := []) : MaskedOTChallengeChoice :=
  { corruptSender := cs
    corruptReceiver := cr
    message₀ := [true, false]
    message₁ := [false, true]
    choiceBit := true
    state := st }

example : (mkChoice false false).coalition = ∅ := by decide
example : (mkChoice true false).coalition = {0} := by decide
example : (mkChoice false true).coalition = {1} := by decide
example : (mkChoice true true).coalition = Finset.univ := by decide

example : ¬ (mkChoice false false).coalition = ({1} : Finset (Fin 2)) := by
  rw [MaskedOTChallengeChoice.coalition_eq_receiver_iff]; decide

example : ¬ (mkChoice true false).coalition = ({1} : Finset (Fin 2)) := by
  rw [MaskedOTChallengeChoice.coalition_eq_receiver_iff]; decide

example : (mkChoice false true).coalition = ({1} : Finset (Fin 2)) :=
  (mkChoice false true).coalition_eq_receiver_iff.mpr ⟨rfl, rfl⟩

example : ¬ (mkChoice true true).coalition = ({1} : Finset (Fin 2)) := by
  rw [MaskedOTChallengeChoice.coalition_eq_receiver_iff]; decide

/-! ### View words and `maskedOTReceiverToKDFDistinguisher` -/

private def five : primeFields.Desc := ⟨5, Nat.prime_five⟩

private def constKDF : primeFields.Desc × List Bool → List Bool := fun _ => [true, false]

example (σ : Bool) (r : primeFields.Carrier five) (c₀ c₁ : List Bool) :
    primeFields.maskedOTReceiverViewWords five (maskedOTReceiverView σ r (c₀, c₁)) =
      ⟨σ, primeFields.encode five r, c₀, c₁⟩ :=
  rfl

/-- Concrete distinguisher comparing the encoded receiver view word against the receiver's output
word, exercising ordinary-import projection certificates on `encMaskedOTReceiverGuessInput`. -/
private def viewEqOutDist (F : PrimeOrderGroupFamily) (_n : ℕ) (d : F.Desc)
    (r : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
      ((i : Fin 2) → OTOut (List Bool) i)) : ProbComp Bool :=
  pure (F.encMaskedOTReceiverViews d r.1 == encMaskedOTOutWords r.2)

private theorem isPPT_viewEqOutDist (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encMaskedOTReceiverGuessInput encBool
      (fun y => viewEqOutDist F y.secParam y.desc (y.views, y.outputs)) :=
  (ComputableInPolyTime.beq
    (F.encMaskedOTReceiverGuessInput_views_polyTime .id')
    (F.encMaskedOTReceiverGuessInput_outputs_polyTime .id')).isPPTOn

private def fixedInputs (σ : Bool) (_n : ℕ) (_d : primeFields.Desc) :
    (i : Fin 2) → OTIn (List Bool) i :=
  Fin.cases (motive := fun i => OTIn (List Bool) i)
    (([true, true], [false, false]) : List Bool × List Bool) fun _ => σ

/-- Concrete PPT certificate for `maskedOTReceiverToKDFDistinguisher` over `primeFields`. -/
example (σ : Bool) :
    (primeFields.maskedOTReceiverToKDFDistinguisher constKDF (fixedInputs σ)
      (viewEqOutDist primeFields)).IsPPT :=
  primeFields.isPPT_maskedOTReceiverToKDFDistinguisher
    (.const [true, false])
    (.const [true, true])
    (.const [false, false])
    (.const σ)
    (isPPT_viewEqOutDist primeFields)

/-! ### Two-stage `MaskedOTRoundEnv` and `roundEnvToKDFDistinguisher` -/

/-- A concrete two-stage environment that decides `true` at `n = 0` and pauses at a `{1}` challenge
with saved state `[true]` for `n > 0`; its guessing stage checks the view against the saved state
and output. -/
private def sampleRoundEnv (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ) : F.MaskedOTRoundEnv where
  choose n _ :=
    if n == 0 then pure (.inl true)
    else pure (.inr
      { corruptSender := false
        corruptReceiver := true
        message₀ := List.replicate (msgLen n) false
        message₁ := List.replicate (msgLen n) true
        choiceBit := false
        state := [true] })
  guess _ d st r :=
    pure ((F.encMaskedOTReceiverViews d r.1 == st) && (encMaskedOTOutWords r.2 == st))

private theorem isPPT_sampleRoundEnv (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    (sampleRoundEnv F msgLen).IsPPT where
  choose := by
    have hzero : ComputableInPolyTime (fun p : ℕ × F.Desc => p.1 == 0)
        (encProd encUnary F.encDesc) encBool :=
      ComputableInPolyTime.beq (by fun_prop) (.const 0)
    have hlen' : ComputableInPolyTime (fun p : ℕ × F.Desc => msgLen p.1)
        (encProd encUnary F.encDesc) encUnary := hlen.comp (by fun_prop)
    have hch : ComputableInPolyTime
        (fun p : ℕ × F.Desc => (Sum.inr
          { corruptSender := false
            corruptReceiver := true
            message₀ := List.replicate (msgLen p.1) false
            message₁ := List.replicate (msgLen p.1) true
            choiceBit := false
            state := [true] } : Bool ⊕ MaskedOTChallengeChoice))
        (encProd encUnary F.encDesc) (encSum encBool encMaskedOTChallengeChoice) :=
      (ComputableInPolyTime.sumInr encBool encMaskedOTChallengeChoice).comp
        (encMaskedOTChallengeChoice_mk_polyTime (.const false) (.const true)
          ((ComputableInPolyTime.bitsReplicate false).comp hlen')
          ((ComputableInPolyTime.bitsReplicate true).comp hlen')
          (.const false) (.const [true]))
    exact (hzero.ite' (.const (Sum.inl true : Bool ⊕ MaskedOTChallengeChoice)) hch).isPPTOn.congr
      fun p => by dsimp only [sampleRoundEnv]; cases p.1 == 0 <;> rfl
  guess := by
    have hv : ComputableInPolyTime
        (fun y : F.MaskedOTReceiverGuessInput =>
          F.encMaskedOTReceiverViews y.desc y.views == y.state)
        F.encMaskedOTReceiverGuessInput encBool :=
      ComputableInPolyTime.beq
        (F.encMaskedOTReceiverGuessInput_views_polyTime .id')
        (F.encMaskedOTReceiverGuessInput_state_polyTime .id')
    have ho : ComputableInPolyTime
        (fun y : F.MaskedOTReceiverGuessInput => encMaskedOTOutWords y.outputs == y.state)
        F.encMaskedOTReceiverGuessInput encBool :=
      ComputableInPolyTime.beq
        (F.encMaskedOTReceiverGuessInput_outputs_polyTime .id')
        (F.encMaskedOTReceiverGuessInput_state_polyTime .id')
    exact (hv.ite' ho (.const false)).isPPTOn.congr fun y => by
      dsimp only [sampleRoundEnv]
      cases (F.encMaskedOTReceiverViews y.desc y.views == y.state) <;> rfl

/-- Receiver-corrupting challenge (`.inr`, `{1}`) runs `E.guess` with the saved state, masked view
words, and receiver output (here `choiceBit = true`, so `message₁ = [false, true]` is chosen and
`message₀ = [true, false]` is masked by `key`). -/
example (n : ℕ) (u v : primeFields.Carrier five) :
    let E : primeFields.MaskedOTRoundEnv :=
      { choose := fun _ _ => pure (.inr (mkChoice false true [true, false]))
        guess := fun _ d st r =>
          pure (st == [true, false] &&
            (primeFields.maskedOTReceiverViewWords d
              (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).message₀ == [false, true] &&
            (primeFields.maskedOTReceiverViewWords d
              (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).message₁ == [true, true] &&
            encMaskedOTOutWords r.2 == [false, true]) }
    primeFields.roundEnvToKDFDistinguisher constKDF E.toRoundEnv n five u v [true, true] =
      pure true := by
  have heq : (mkChoice false true [true, false]).coalition = ({1} : Finset (Fin 2)) :=
    (mkChoice false true [true, false]).coalition_eq_receiver_iff.mpr ⟨rfl, rfl⟩
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
    PrimeOrderGroupFamily.MaskedOTRoundEnv.toRoundEnv, map_pure, pure_bind, Sum.map_inr,
    heq, ↓reduceDIte]
  rfl

/-- Non-receiver challenges (`{0}`) are rejected with `pure false` by `roundEnvToKDFDistinguisher`
even when emitted via `MaskedOTRoundEnv.toRoundEnv`. -/
example (n : ℕ) (d : primeFields.Desc) (u v : primeFields.Carrier d) (key : List Bool) :
    let E : primeFields.MaskedOTRoundEnv :=
      { choose := fun _ _ => pure (.inr (mkChoice true false [true]))
        guess := fun _ _ _ _ => pure true }
    primeFields.roundEnvToKDFDistinguisher constKDF E.toRoundEnv n d u v key = pure false := by
  have hne : (mkChoice true false [true]).coalition ≠ ({1} : Finset (Fin 2)) := by
    rw [ne_eq, MaskedOTChallengeChoice.coalition_eq_receiver_iff]; decide
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
    PrimeOrderGroupFamily.MaskedOTRoundEnv.toRoundEnv, map_pure, pure_bind, Sum.map_inr,
    dite_eq_right hne]

/-- Decided branch (`.inl true`) is returned directly at `n = 0`. -/
example (d : primeFields.Desc) (u v : primeFields.Carrier d) (key : List Bool) :
    primeFields.roundEnvToKDFDistinguisher constKDF
      (sampleRoundEnv primeFields fun _ => 2).toRoundEnv 0 d u v key = pure true := by
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher,
    PrimeOrderGroupFamily.MaskedOTRoundEnv.toRoundEnv, sampleRoundEnv, beq_self_eq_true,
    ↓reduceIte, map_pure, Sum.map_inl, id_eq, pure_bind]

/-- Concrete PPT certificate for `roundEnvToKDFDistinguisher` over `primeFields` with growing
key length `msgLen n = n + 1`. -/
example :
    (primeFields.roundEnvToKDFDistinguisher constKDF
      (sampleRoundEnv primeFields (· + 1)).toRoundEnv).IsPPT :=
  primeFields.isPPT_roundEnvToKDFDistinguisher (.const [true, false])
    (isPPT_sampleRoundEnv primeFields (by fun_prop))

/-! ### Ideal-pad asymptotic `SecureKDF` corollaries -/

private def repInputs (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ) (n : ℕ) (_d : F.Desc) :
    (i : Fin 2) → OTIn (List Bool) i :=
  Fin.cases (motive := fun i => OTIn (List Bool) i)
    (List.replicate (msgLen n) false, List.replicate (msgLen n) true) fun _ => false

/-- Applying `SecureKDF.negligible_kdfMaskedOT_receiver_ideal` with growing key length
`msgLen n`. -/
example {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H msgLen)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hlen : ComputableInPolyTime msgLen encUnary encUnary)
    (hH_len : ∀ n (r : F.Carrier (d n)), (H (d n, F.encode (d n) r)).length = msgLen n) :
    Negligible fun n =>
      semiHonestAdvantage (maskedOT (F.kdfMask H (d n)) (F.kdfMask H (d n)) (F.kdfPads (d n)))
        (otWorld (F.Carrier (d n))) (otFunctionality (List Bool)) {1}
        (maskedOTReceiverSim (F.kdfMask H (d n)) (F.kdfPads (d n))
          (Cslib.BitString.sampleList (msgLen n)))
        (repInputs F msgLen n (d n)) (viewEqOutDist F n (d n)) := by
  have hm₀ : ComputableInPolyTime (fun p : ℕ × F.Desc => (repInputs F msgLen p.1 p.2 0).1)
      (encProd encUnary F.encDesc) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (hlen.comp (by fun_prop))
  have hm₁ : ComputableInPolyTime (fun p : ℕ × F.Desc => (repInputs F msgLen p.1 p.2 0).2)
      (encProd encUnary F.encDesc) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (hlen.comp (by fun_prop))
  have hσ : ComputableInPolyTime (fun p : ℕ × F.Desc => (repInputs F msgLen p.1 p.2 1 : Bool))
      (encProd encUnary F.encDesc) encBool := .const false
  exact PrimeOrderGroupFamily.SecureKDF.negligible_kdfMaskedOT_receiver_ideal hKDF hH_pt
    hm₀ hm₁ hσ (isPPT_viewEqOutDist F) hH_len (fun _ => List.length_replicate)

/-- Applying `SecureKDF.negligible_roundGame_kdfMaskedOT_ideal` with support-scoped growing key
length `msgLen n`. -/
example {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hKDF : F.SecureKDF setup H msgLen)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hlen : ComputableInPolyTime msgLen encUnary encUnary)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)))
    (hH_len : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n) :
    Negligible fun n =>
      Game.advantage
        ((setup n).bind fun d => (ProbComp.eval ((sampleRoundEnv F msgLen).toRoundEnv n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm n d J) q)))
        ((setup n).bind fun d => (ProbComp.eval ((sampleRoundEnv F msgLen).toRoundEnv n d)).bind
          (roundGame fun _ J q =>
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)).realJoint
              (otWorld (F.Carrier d)) J q)) := by
  refine PrimeOrderGroupFamily.SecureKDF.negligible_roundGame_kdfMaskedOT_ideal hKDF hH_pt Sm hSm
    (isPPT_sampleRoundEnv F hlen) hH_len fun n d _ ch hch => ?_
  dsimp only [sampleRoundEnv] at hch
  split_ifs at hch
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hch
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Sum.inr.injEq] at hch
    subst hch
    exact ⟨(MaskedOTChallengeChoice.coalition_eq_receiver_iff _).mpr ⟨rfl, rfl⟩,
      List.length_replicate⟩

end CslibFrontierTests.Crypto.MaskedOTKDFPPT
