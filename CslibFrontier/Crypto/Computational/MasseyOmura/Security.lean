/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MasseyOmura.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Single fresh-key passive eavesdropper security of Massey–Omura under DDH

This module proves **single fresh-key transcript passive eavesdropper security** (real-vs-random
and two-message IND-CPA) for the strict-PPT word-level Massey–Omura three-pass protocol
(`CslibFrontier/Crypto/Computational/MasseyOmura/Scheme.lean`) over any `PrimeOrderGroupFamily`
`F`, reducing directly to `PrimeOrderGroupFamily.DDH` (no new hardness assumptions).

## Source attribution, DDH premise, and theorem scope

* **Protocol source ([MasseyOmura1986], U.S. Patent 4,567,600, Fig. 1)**: describes the three-pass
  inverse-exponent algebra in a finite-field multiplicative embodiment with authenticated message
  origin, which maps to `Protocols.MasseyOmura.run` and `Protocols.MasseyOmura.decrypt_run`. Here,
  as in `Scheme.lean`, the protocol is lifted to any `PrimeOrderGroupFamily`, uses bounded clamped
  exponent draws (`sampleExp` + `unitOrOne`), and operates over an unauthenticated channel.
* **DDH premise ([BonehShoup2023], v0.6, Section 10.5.2, Attack Game 10.6, p. 410; Definition
  10.8, p. 411; Definition 10.9, p. 413)**: supports the prime-order group-family DDH assumption.
  Whereas Section 10.5.2 fixes an efficient group-generation setup algorithm, `F.DDH setup` works
  over an arbitrary supplied setup law `setup : ℕ → PMF F.Desc`.
* **Single fresh-key transcript on the nonzero generator-exponent interface**: each game produces
  one transcript with freshly sampled keys `(keyA, keyB) ← F.masseyOmuraSampleKeys n d` for a
  plaintext specified by a nonzero scalar exponent `k : ℕ` (`k % F.order d ≠ 0`), embedded as
  `m = (k : ZMod (F.order d)) • F.generator d`. Two aspects of this interface are structural:
  1. **Nonzero restriction (`k % F.order d ≠ 0`)**: the group identity `m = 0` is a fixed point of
     all three passes (`masseyOmuraRun_zero`). Removing the nonzero check yields
     `masseyOmuraINDCPAGameUnrestricted`, where the PPT adversary `masseyOmuraZeroDistinguisher`
     achieves exact distinguishing advantage `1` (`not_masseyOmuraINDCPA_unrestricted`).
  2. **Generator-exponent representation (`m = k • g`)**: given a fixed-generator DDH challenge
     `(u, v, w) = (a • g, b • g, c • g)`, computing `(a • m, c • m, b • m)` for an arbitrary
     unknown-discrete-logarithm group element `m` would require solving CDH. With `k` known, the
     reduction computes `c₁ = k • u`, `c₂ = k • w`, `c₃ = k • v` in polynomial time. In the real
     DDH world this matches the real Massey–Omura transcript within statistical distance
     `2 / 2 ^ n + 2 / F.order d` (from `sampleExp` and clamping non-units via `unitOrOne`); in the
     random DDH world, multiplication by nonzero `(k : ZMod (F.order d))` is a bijection on
     `ZMod (F.order d)`, so the induced transcript distribution is *identically* three independent
     uniform group elements.
* **Passive eavesdroppers only**: as shown in `Scheme.lean`, an unauthenticated active
  man-in-the-middle adversary recovers every plaintext with probability `1`
  (`masseyOmuraMitM_recovers_exact`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraChooseOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOChooseOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraINDCPAChooseOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOINDCPAChooseOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraChooseInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOChooseInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraGuessInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOGuessInput`: named adversary input/output records and
  their `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraRealRandomAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRandomGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraRealRandom`: single fresh-key passive
  real-vs-random transcript indistinguishability on the nonzero generator-exponent interface.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraToDDH`: certified PPT reduction to `DDH`.
* `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraINDCPAAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraINDCPAGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraINDCPA`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indCpaToRealRandom`: single fresh-key two-message
  left-vs-right passive eavesdropper IND-CPA game and reduction to real-vs-random security.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraINDCPAGameUnrestricted`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraZeroGuess`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraZeroDistinguisher`: unrestricted game allowing
  `m = 0`, shared zero-pass1 PPT selector, and exact PPT distinguisher.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_masseyOmuraKeyGen_le`: replacing one
  `masseyOmuraKeyGen` encryption exponent by a uniform element of `ZMod (F.order d)` changes game
  advantage by at most `1 / 2 ^ n + 1 / F.order d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_masseyOmuraToDDH`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_masseyOmuraRealRandom_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.masseyOmura_realRandom`: quantitative and asymptotic
  single fresh-key real-vs-random passive transcript security under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_masseyOmuraINDCPA_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.masseyOmura_indCpa`: single fresh-key two-message
  passive eavesdropper IND-CPA security under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraZeroGuess`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_masseyOmuraUnrestricted_zeroDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_masseyOmuraINDCPA_unrestricted`: permitting `m = 0`
  yields exact distinguishing advantage `1`.

## References

* [J. L. Massey, J. K. Omura, *Method and Apparatus for Maintaining the Privacy of Digital Messages
  Conveyed by Public Transmission* (U.S. Patent 4,567,600, Fig. 1)][MasseyOmura1986].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5.2 (Attack Game 10.6, p. 410; Definition 10.8, p. 411;
  Definition 10.9, p. 413).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript)
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Named adversary data records and `enc_structure` encodings -/

/-- Phase-1 output of a Massey–Omura real-vs-random eavesdropper: chosen plaintext exponent
`plaintextExp` (representing `plaintextExp • g`) and saved adversary `state`. -/
structure MasseyOmuraChooseOutput where
  /-- Chosen plaintext exponent `k` representing `k • g`. -/
  plaintextExp : ℕ
  /-- Adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Encoding of `MasseyOmuraChooseOutput` as the framed pair `(plaintextExp, state)`
(`encMOChooseOutput_apply`). -/
enc_structure encMOChooseOutput : MasseyOmuraChooseOutput where
  plaintextExp : encNat, state : encBits

/-- Phase-1 output of a Massey–Omura two-message IND-CPA eavesdropper: left and right plaintext
exponents `(leftExp, rightExp)` and saved adversary `state`. -/
structure MasseyOmuraINDCPAChooseOutput where
  /-- Left challenge plaintext exponent `k₀` (encrypted when `b = false`). -/
  leftExp : ℕ
  /-- Right challenge plaintext exponent `k₁` (encrypted when `b = true`). -/
  rightExp : ℕ
  /-- Adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Encoding of `MasseyOmuraINDCPAChooseOutput` as the right-nested framed triple
`(leftExp, (rightExp, state))` (`encMOINDCPAChooseOutput_apply`). -/
enc_structure encMOINDCPAChooseOutput : MasseyOmuraINDCPAChooseOutput where
  leftExp : encNat, rightExp : encNat, state : encBits

variable (F : PrimeOrderGroupFamily)

/-- Phase-1 input to a Massey–Omura passive eavesdropper: unary security parameter `secParam` and
public group parameters `groupParameters`. -/
structure MasseyOmuraChooseInput where
  /-- Security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters selecting the group, prime order, and generator within `F`. -/
  groupParameters : F.Desc

/-- Encoding of `MasseyOmuraChooseInput` as the framed pair `(1ⁿ, d)`
(`encMOChooseInput_apply`). -/
enc_structure encMOChooseInput (F : PrimeOrderGroupFamily) : MasseyOmuraChooseInput F where
  secParam : encUnary, groupParameters : F.encDesc

/-- Phase-2 input to a Massey–Omura passive eavesdropper: Phase-1 parameters (`secParam`,
`groupParameters`), the three-pass word `transcript`, and saved adversary `state`. -/
structure MasseyOmuraGuessInput extends F.MasseyOmuraChooseInput where
  /-- Public three-pass word transcript `⟨pass1, pass2, pass3⟩`. -/
  transcript : Transcript (List Bool)
  /-- Adversary state saved from Phase 1. -/
  state : List Bool

/-- Encoding of `MasseyOmuraGuessInput` as the right-nested framed tuple
`(1ⁿ, (d, (transcript, state)))` (`encMOGuessInput_apply`). -/
enc_structure encMOGuessInput (F : PrimeOrderGroupFamily) : MasseyOmuraGuessInput F
    flattened toMasseyOmuraChooseInput : (F.encMOChooseInput) where
  secParam : encUnary, groupParameters : F.encDesc,
  transcript : encMOTranscript, state : encBits

/-! ### Clamped-unit exponent sampling bound -/

/-- Replacing a uniform residue `α : ZMod (F.order d)` by `if α = 0 then 1 else α` changes the
advantage of any continuation by at most `1 / F.order d`. -/
theorem advantage_bind_uniform_clamp_le (d : F.Desc) (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => k (if α = 0 then 1 else α))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      1 / (F.order d : ℝ≥0) := by
  let err : ZMod (F.order d) → Game := fun α => PMF.pure (decide (α = 0))
  have hpoint : ∀ α : ZMod (F.order d),
      k (if α = 0 then 1 else α) true ≤ k α true + err α true ∧
        k α true ≤ k (if α = 0 then 1 else α) true + err α true := by
    intro α
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte, err, decide_true, PMF.pure_apply]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · simp [hα]
  have hle := Game.advantage_bind_le_succProbability_bind
    (PMF.uniformOfFintype (ZMod (F.order d)))
    (fun α => k (if α = 0 then 1 else α)) k err hpoint
  have herr : Game.succProbability
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind err) = 1 / (F.order d : ℝ≥0) := by
    have hval : ((PMF.uniformOfFintype (ZMod (F.order d))).bind err) true =
        (F.order d : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply, tsum_fintype]
      simp [err, PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true)]
    rw [Game.succProbability, hval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
  exact hle.trans_eq herr

/-- Replacing the encryption exponent of `masseyOmuraKeyGen n d` by a uniform element of
`ZMod (F.order d)` changes game advantage by at most `1 / 2 ^ n + 1 / F.order d`. -/
theorem advantage_bind_masseyOmuraKeyGen_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun key =>
        k (key.encExp : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      1 / 2 ^ n + 1 / (F.order d : ℝ≥0) := by
  have heq : ((ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun key =>
      k (key.encExp : ZMod (F.order d))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        k (if (r : ZMod (F.order d)) = 0 then 1 else (r : ZMod (F.order d))) := by
    simp only [masseyOmuraKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, F.masseyOmuraKeyPair_encExp_cast]
  rw [heq]
  exact (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => k (if α = 0 then 1 else α)) _).trans
    (add_le_add (F.advantage_bind_sampleExp_le n d (fun α => k (if α = 0 then 1 else α)))
      (F.advantage_bind_uniform_clamp_le d k))

/-! ### Single fresh-key passive real-vs-random security -/

/-- A two-stage passive eavesdropper distinguishing one fresh-key Massey–Omura transcript for a
chosen nonzero generator-exponent plaintext `k • g` from three independent uniform group
elements. -/
structure MasseyOmuraRealRandomAdversary where
  /-- Phase 1: given `(1ⁿ, d)`, choose a plaintext exponent `plaintextExp` (representing
  `plaintextExp • g`) and saved `state`. Outputs with `plaintextExp % F.order d = 0` are rejected
  by the game. -/
  choose : ℕ → F.Desc → ProbComp MasseyOmuraChooseOutput
  /-- Phase 2: given `(1ⁿ, d, t, st)`, output a distinguishing bit. -/
  guess : ℕ → F.Desc → Transcript (List Bool) → List Bool → ProbComp Bool

variable {F} in
/-- A real-vs-random eavesdropper is PPT when both stages are uniform strict PPT on their named
record encodings `F.encMOChooseInput`, `encMOChooseOutput`, and `F.encMOGuessInput`. -/
def MasseyOmuraRealRandomAdversary.IsPPT (A : F.MasseyOmuraRealRandomAdversary) : Prop :=
  IsPPTOn F.encMOChooseInput encMOChooseOutput (fun x => A.choose x.secParam x.groupParameters) ∧
    IsPPTOn F.encMOGuessInput encBool
      (fun x => A.guess x.secParam x.groupParameters x.transcript x.state)

variable {F} in
/-- Unfolding lemma for `MasseyOmuraRealRandomAdversary.IsPPT`. -/
@[simp] theorem MasseyOmuraRealRandomAdversary.isPPT_iff
    (A : F.MasseyOmuraRealRandomAdversary) :
    A.IsPPT ↔
      IsPPTOn F.encMOChooseInput encMOChooseOutput
          (fun x => A.choose x.secParam x.groupParameters) ∧
        IsPPTOn F.encMOGuessInput encBool
          (fun x => A.guess x.secParam x.groupParameters x.transcript x.state) :=
  Iff.rfl

/-- Fixed-group real passive eavesdropper experiment: `A.choose` selects `⟨k, st⟩`; if
`k % F.order d = 0` the game outputs `false`, and otherwise `A.guess` receives one fresh-key
`masseyOmuraTranscript` encrypting `(k : ZMod (F.order d)) • F.generator d`. -/
noncomputable def masseyOmuraRealExperiment (n : ℕ) (d : F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) : Game :=
  (ProbComp.eval (A.choose n d)).bind fun out =>
    if out.plaintextExp % F.order d = 0 then PMF.pure false
    else
      (ProbComp.eval (F.masseyOmuraTranscript n d
        (F.encode d ((out.plaintextExp : ZMod (F.order d)) • F.generator d)))).bind fun t =>
        ProbComp.eval (A.guess n d t out.state)

/-- Fixed-group random passive eavesdropper experiment: `A.choose` selects `⟨k, st⟩`; if
`k % F.order d = 0` the game outputs `false`, and otherwise `A.guess` receives three independent
uniform encoded group elements `⟨encode (u₁ • g), encode (u₂ • g), encode (u₃ • g)⟩`. -/
noncomputable def masseyOmuraRandomExperiment (n : ℕ) (d : F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) : Game :=
  (ProbComp.eval (A.choose n d)).bind fun out =>
    if out.plaintextExp % F.order d = 0 then PMF.pure false
    else
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₃ =>
            ProbComp.eval (A.guess n d
              ⟨F.encode d (u₁ • F.generator d),
               F.encode d (u₂ • F.generator d),
               F.encode d (u₃ • F.generator d)⟩ out.state)

/-- Real passive eavesdropper game averaged over `setup n`. -/
noncomputable def masseyOmuraRealGame (setup : ℕ → PMF F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d => F.masseyOmuraRealExperiment n d A

/-- Random passive eavesdropper game averaged over `setup n`. -/
noncomputable def masseyOmuraRandomGame (setup : ℕ → PMF F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d => F.masseyOmuraRandomExperiment n d A

/-- Single fresh-key passive eavesdropper real-vs-random transcript indistinguishability on the
nonzero generator-exponent interface `k • g`. -/
def MasseyOmuraRealRandom (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (F.masseyOmuraRealGame setup) (F.masseyOmuraRandomGame setup)
    MasseyOmuraRealRandomAdversary.IsPPT

/-! ### Reduction to `PrimeOrderGroupFamily.DDH` -/

/-- Executable DDH distinguisher wrapping a Massey–Omura real-vs-random eavesdropper `A`: given a
DDH triple `(u, v, w)`, it runs `out ← A.choose n d`, aborts with `false` if
`out.plaintextExp % q = 0`, and otherwise feeds `⟨k • u, k • w, k • v⟩` to `A.guess`. -/
noncomputable def masseyOmuraToDDH (A : F.MasseyOmuraRealRandomAdversary) :
    F.DDHDistinguisher :=
  fun n d u v w => do
    let out ← A.choose n d
    if out.plaintextExp % F.order d = 0 then return false
    else
      let k := out.plaintextExp
      let c₁ := F.smul (d, k, F.encode d u)
      let c₂ := F.smul (d, k, F.encode d w)
      let c₃ := F.smul (d, k, F.encode d v)
      A.guess n d ⟨c₁, c₂, c₃⟩ out.state

private lemma computableInPolyTime_ddhToGuessInput :
    ComputableInPolyTime
      (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
        let d := p.1.groupParameters
        let k := p.2.plaintextExp
        MasseyOmuraGuessInput.mk ⟨p.1.secParam, d⟩
          ⟨F.smul (d, k, F.encode d p.1.leftPublic),
           F.smul (d, k, F.encode d p.1.candidateShared),
           F.smul (d, k, F.encode d p.1.rightPublic)⟩ p.2.state)
      (encProd F.encDDHInput encMOChooseOutput) F.encMOGuessInput := by
  let encP := encProd F.encDDHInput encMOChooseOutput
  have hc₁ : ComputableInPolyTime
      (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
        F.smul (p.1.groupParameters, p.2.plaintextExp,
          F.encode p.1.groupParameters p.1.leftPublic)) encP encBits := by fun_prop
  have hc₂ : ComputableInPolyTime
      (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
        F.smul (p.1.groupParameters, p.2.plaintextExp,
          F.encode p.1.groupParameters p.1.candidateShared)) encP encBits := by fun_prop
  have hc₃ : ComputableInPolyTime
      (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
        F.smul (p.1.groupParameters, p.2.plaintextExp,
          F.encode p.1.groupParameters p.1.rightPublic)) encP encBits := by fun_prop
  exact F.encMOGuessInput_mk_polyTime (by fun_prop) (by fun_prop)
    (encMOTranscript_mk_polyTime hc₁ hc₂ hc₃) (by fun_prop)

private lemma computableInPolyTime_decide_mod_order_eq_zero {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {k : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a => decide (k a % F.order (d a) = 0)) enc encBool :=
  ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hk (F.computableInPolyTime_order.comp hd))
    (ComputableInPolyTime.const 0)

variable {F} in
/-- `masseyOmuraToDDH` preserves uniform strict PPT. -/
theorem isPPT_masseyOmuraToDDH {A : F.MasseyOmuraRealRandomAdversary} (hA : A.IsPPT) :
    (F.masseyOmuraToDDH A).IsPPT := by
  unfold DDHDistinguisher.IsPPT masseyOmuraToDDH
  have hChoose : IsPPTOn F.encDDHInput encMOChooseOutput
      (fun x : F.DDHInput => A.choose x.secParam x.groupParameters) :=
    hA.1.preprocess
      (prepare := fun x : F.DDHInput => MasseyOmuraChooseInput.mk x.secParam x.groupParameters)
      (by fun_prop)
  have hCont : IsPPTOn (encProd F.encDDHInput encMOChooseOutput) encBool
      (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
        if p.2.plaintextExp % F.order p.1.groupParameters = 0 then pure false
        else
          let d := p.1.groupParameters
          let k := p.2.plaintextExp
          let c₁ := F.smul (d, k, F.encode d p.1.leftPublic)
          let c₂ := F.smul (d, k, F.encode d p.1.candidateShared)
          let c₃ := F.smul (d, k, F.encode d p.1.rightPublic)
          A.guess p.1.secParam d ⟨c₁, c₂, c₃⟩ p.2.state) := by
    let encP := encProd F.encDDHInput encMOChooseOutput
    have hCond : ComputableInPolyTime
        (fun p : F.DDHInput × MasseyOmuraChooseOutput =>
          decide (p.2.plaintextExp % F.order p.1.groupParameters = 0)) encP encBool :=
      F.computableInPolyTime_decide_mod_order_eq_zero (by fun_prop) (by fun_prop)
    exact IsPPTOn.ite hCond (ComputableInPolyTime.const false).isPPTOn
      (hA.2.preprocess F.computableInPolyTime_ddhToGuessInput)
  exact hChoose.bind_with hCont

private lemma eval_masseyOmuraTranscript_encode_smul (n : ℕ) (d : F.Desc) (k : ℕ)
    (cont : Transcript (List Bool) → Game) :
    (ProbComp.eval (F.masseyOmuraTranscript n d
      (F.encode d ((k : ZMod (F.order d)) • F.generator d)))).bind cont =
      (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyA =>
        (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyB =>
          cont ⟨F.encode d (((keyA.encExp : ZMod (F.order d)) *
                  (k : ZMod (F.order d))) • F.generator d),
                F.encode d ((((keyA.encExp : ZMod (F.order d)) *
                  (keyB.encExp : ZMod (F.order d))) * (k : ZMod (F.order d))) • F.generator d),
                F.encode d (((keyB.encExp : ZMod (F.order d)) *
                  (k : ZMod (F.order d))) • F.generator d)⟩ := by
  simp only [masseyOmuraTranscript, masseyOmuraSampleKeys, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keyA hA => ?_
  refine PMF.bind_congr_on_support _ _ _ fun keyB _ => ?_
  rw [F.masseyOmuraRun_encode_eq d keyB.encExp (F.masseyOmuraKeyGen_modEq_one n d hA)]
  simp only [smul_smul]

private lemma ddhReal_masseyOmuraToDDH_eq (n : ℕ) (d : F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) :
    ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (F.masseyOmuraToDDH A n d)) =
      (ProbComp.eval (A.choose n d)).bind fun out =>
        if out.plaintextExp % F.order d = 0 then PMF.pure false
        else
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
              ProbComp.eval (A.guess n d
                ⟨F.encode d ((a * (out.plaintextExp : ZMod (F.order d))) • F.generator d),
                 F.encode d (((a * b) * (out.plaintextExp : ZMod (F.order d))) • F.generator d),
                 F.encode d ((b * (out.plaintextExp : ZMod (F.order d))) • F.generator d)⟩
                out.state) := by
  rw [eval_ddhRealExperiment]
  simp only [masseyOmuraToDDH, ProbComp.eval_bind]
  trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
    (ProbComp.eval (A.choose n d)).bind fun out =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        if out.plaintextExp % F.order d = 0 then PMF.pure false
        else ProbComp.eval (A.guess n d
          ⟨F.smul (d, out.plaintextExp, F.encode d (a • F.generator d)),
           F.smul (d, out.plaintextExp, F.encode d ((a * b) • F.generator d)),
           F.smul (d, out.plaintextExp, F.encode d (b • F.generator d))⟩ out.state))
  · refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    split_ifs <;> simp
  · rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    by_cases hk : out.plaintextExp % F.order d = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, F.smul_encode, smul_smul]
      refine congrArg (PMF.bind _) (funext fun a => ?_)
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      simp [mul_comm]

/-- Fixed-group distance between `masseyOmuraRealExperiment` and the real DDH world under
`masseyOmuraToDDH` is at most `2 / 2 ^ n + 2 / F.order d`. -/
theorem advantage_masseyOmuraRealExperiment_ddhReal_le (n : ℕ) (d : F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) :
    Game.advantage (F.masseyOmuraRealExperiment n d A)
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (F.masseyOmuraToDDH A n d))) ≤
      2 / 2 ^ n + 2 / (F.order d : ℝ≥0) := by
  rw [F.ddhReal_masseyOmuraToDDH_eq]
  unfold masseyOmuraRealExperiment
  refine Game.advantage_bind_le_nnreal _ _ _ fun out => ?_
  by_cases hk : out.plaintextExp % F.order d = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, F.eval_masseyOmuraTranscript_encode_smul]
    let inner : ZMod (F.order d) → ZMod (F.order d) → Game := fun a b =>
      ProbComp.eval (A.guess n d
        ⟨F.encode d ((a * (out.plaintextExp : ZMod (F.order d))) • F.generator d),
         F.encode d (((a * b) * (out.plaintextExp : ZMod (F.order d))) • F.generator d),
         F.encode d ((b * (out.plaintextExp : ZMod (F.order d))) • F.generator d)⟩ out.state)
    let mid : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyB =>
        inner a (keyB.encExp : ZMod (F.order d))
    have h1 : Game.advantage
        ((ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyA =>
          (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyB =>
            inner (keyA.encExp : ZMod (F.order d)) (keyB.encExp : ZMod (F.order d))) mid ≤
        1 / 2 ^ n + 1 / (F.order d : ℝ≥0) :=
      F.advantage_bind_masseyOmuraKeyGen_le n d fun a =>
        (ProbComp.eval (F.masseyOmuraKeyGen n d)).bind fun keyB =>
          inner a (keyB.encExp : ZMod (F.order d))
    have h2 : Game.advantage mid
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => inner a b) ≤
        1 / 2 ^ n + 1 / (F.order d : ℝ≥0) :=
      Game.advantage_bind_le_nnreal _ _ _ fun a =>
        F.advantage_bind_masseyOmuraKeyGen_le n d (inner a)
    calc Game.advantage _ _ ≤ Game.advantage _ mid + Game.advantage mid _ :=
          Game.advantage_triangle _ mid _
      _ ≤ (1 / 2 ^ n + 1 / (F.order d : ℝ≥0)) + (1 / 2 ^ n + 1 / (F.order d : ℝ≥0)) :=
          add_le_add h1 h2
      _ = 2 / 2 ^ n + 2 / (F.order d : ℝ≥0) := by ring

private lemma bind_three_comm_choose {α β γ : Type*} (μ : PMF α) (ν : PMF β)
    (f : α → α → α → β → PMF γ) :
    (μ.bind fun a => μ.bind fun b => μ.bind fun c => ν.bind fun p => f a b c p) =
      ν.bind fun p => μ.bind fun a => μ.bind fun b => μ.bind fun c => f a b c p := by
  have h1 : ∀ a b, (μ.bind fun c => ν.bind fun p => f a b c p) =
      ν.bind fun p => μ.bind fun c => f a b c p := fun _ _ => PMF.bind_comm _ _ _
  simp_rw [h1]
  have h2 : ∀ a, (μ.bind fun b => ν.bind fun p => μ.bind fun c => f a b c p) =
      ν.bind fun p => μ.bind fun b => μ.bind fun c => f a b c p := fun _ => PMF.bind_comm _ _ _
  simp_rw [h2]
  exact PMF.bind_comm _ _ _

private lemma uniform_bind_mulLeft₀_triple (d : F.Desc) {k : ZMod (F.order d)} (hk : k ≠ 0)
    (g : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          g (k * a) (k * c) (k * b)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₃ => g u₁ u₂ u₃ := by
  let e := Equiv.mulLeft₀ k hk
  rw [show ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c => g (k * a) (k * c) (k * b)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c => g u₁ (e c) (e b) from
    PMF.uniformOfFintype_bind_equiv e fun u₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c => g u₁ (e c) (e b)]
  refine congrArg (PMF.bind _) (funext fun u₁ => ?_)
  rw [PMF.bind_comm, PMF.uniformOfFintype_bind_equiv e fun u₂ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => g u₁ u₂ (e b)]
  refine congrArg (PMF.bind _) (funext fun u₂ => ?_)
  exact PMF.uniformOfFintype_bind_equiv e fun u₃ => g u₁ u₂ u₃

/-- Exact identity in the random DDH world: because nonzero `(k : ZMod (F.order d))` acts as a
bijection on `ZMod (F.order d)`, scaling `(u, w, v)` by `k` produces three independent uniform
encoded group elements with zero statistical loss. -/
theorem masseyOmuraRandomExperiment_eq_ddhRandom (n : ℕ) (d : F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) :
    F.masseyOmuraRandomExperiment n d A =
      ProbComp.eval
        (ddhRandomExperiment (F.order d) (F.generator d) (F.masseyOmuraToDDH A n d)) := by
  symm
  rw [eval_ddhRandomExperiment]
  simp only [masseyOmuraToDDH, ProbComp.eval_bind]
  rw [bind_three_comm_choose]
  unfold masseyOmuraRandomExperiment
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  by_cases hk : out.plaintextExp % F.order d = 0
  · simp [hk]
  · have hkz : (out.plaintextExp : ZMod (F.order d)) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      exact hk
    simp only [hk, ↓reduceIte, F.smul_encode, smul_smul]
    exact F.uniform_bind_mulLeft₀_triple d hkz fun u₁ u₂ u₃ =>
      ProbComp.eval (A.guess n d
        ⟨F.encode d (u₁ • F.generator d),
         F.encode d (u₂ • F.generator d),
         F.encode d (u₃ • F.generator d)⟩ out.state)

/-- **Quantitative single fresh-key passive real-vs-random reduction to DDH**: when every supported
group at parameter `n` has order at least `m > 0`, any real-vs-random eavesdropper's advantage on
the nonzero generator-exponent interface is at most the DDH advantage of `masseyOmuraToDDH A` plus
`2 / 2 ^ n + 2 / m`. -/
theorem advantage_masseyOmuraRealRandom_le (setup : ℕ → PMF F.Desc)
    (A : F.MasseyOmuraRealRandomAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage (F.masseyOmuraRealGame setup A n) (F.masseyOmuraRandomGame setup A n) ≤
      Game.advantage (F.ddhRealGame setup (F.masseyOmuraToDDH A) n)
        (F.ddhRandomGame setup (F.masseyOmuraToDDH A) n) + (2 / 2 ^ n + 2 / m) := by
  have hreal : Game.advantage (F.masseyOmuraRealGame setup A n)
      (F.ddhRealGame setup (F.masseyOmuraToDDH A) n) ≤ 2 / 2 ^ n + 2 / m := by
    refine Game.advantage_bind_le_of_support (setup n) _ _ fun d hd => ?_
    refine (F.advantage_masseyOmuraRealExperiment_ddhReal_le n d A).trans ?_
    gcongr
    exact_mod_cast hm d hd
  have hrand : F.masseyOmuraRandomGame setup A n =
      F.ddhRandomGame setup (F.masseyOmuraToDDH A) n := by
    unfold masseyOmuraRandomGame ddhRandomGame Game.withSetup
    exact congrArg (PMF.bind (setup n))
      (funext fun d => F.masseyOmuraRandomExperiment_eq_ddhRandom n d A)
  rw [hrand]
  have htri := Game.advantage_triangle (F.masseyOmuraRealGame setup A n)
    (F.ddhRealGame setup (F.masseyOmuraToDDH A) n)
    (F.ddhRandomGame setup (F.masseyOmuraToDDH A) n)
  calc Game.advantage (F.masseyOmuraRealGame setup A n)
        (F.ddhRandomGame setup (F.masseyOmuraToDDH A) n)
      ≤ _ := htri
    _ ≤ (2 / 2 ^ n + 2 / m) + Game.advantage (F.ddhRealGame setup (F.masseyOmuraToDDH A) n)
          (F.ddhRandomGame setup (F.masseyOmuraToDDH A) n) :=
        add_le_add hreal le_rfl
    _ = _ := add_comm _ _

/-- **Single fresh-key passive real-vs-random security of Massey–Omura under DDH**: when every
supported group at parameter `n` has order at least `m n > 0` with `1 / m n` negligible,
`F.DDH setup` (over the supplied setup law `setup`) implies that a single fresh-key Massey–Omura
transcript on the nonzero generator-exponent interface `k • g` is indistinguishable from three
independent uniform group elements. -/
theorem DDH.masseyOmura_realRandom {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.MasseyOmuraRealRandom setup := by
  intro A hA
  have hddh := hDDH _ (isPPT_masseyOmuraToDDH hA)
  negligible using fun n => F.advantage_masseyOmuraRealRandom_le setup A n (m n) (hm0 n) (hm n)

/-! ### Single fresh-key two-message passive eavesdropper IND-CPA security -/

/-- A two-stage passive eavesdropper for single fresh-key left-vs-right IND-CPA security of
Massey–Omura on nonzero generator-exponent plaintexts `k₀ • g` and `k₁ • g`. -/
structure MasseyOmuraINDCPAAdversary where
  /-- Phase 1: given `(1ⁿ, d)`, choose two plaintext exponents `(leftExp, rightExp)` and saved
  `state`. Outputs with `leftExp % F.order d = 0` or `rightExp % F.order d = 0` are rejected by the
  game. -/
  choose : ℕ → F.Desc → ProbComp MasseyOmuraINDCPAChooseOutput
  /-- Phase 2: given `(1ⁿ, d, t, st)`, output a distinguishing bit. -/
  guess : ℕ → F.Desc → Transcript (List Bool) → List Bool → ProbComp Bool

variable {F} in
/-- An IND-CPA passive eavesdropper is PPT when both stages are uniform strict PPT on their named
record encodings `F.encMOChooseInput`, `encMOINDCPAChooseOutput`, and `F.encMOGuessInput`. -/
def MasseyOmuraINDCPAAdversary.IsPPT (A : F.MasseyOmuraINDCPAAdversary) : Prop :=
  IsPPTOn F.encMOChooseInput encMOINDCPAChooseOutput
      (fun x => A.choose x.secParam x.groupParameters) ∧
    IsPPTOn F.encMOGuessInput encBool
      (fun x => A.guess x.secParam x.groupParameters x.transcript x.state)

variable {F} in
/-- Unfolding lemma for `MasseyOmuraINDCPAAdversary.IsPPT`. -/
@[simp] theorem MasseyOmuraINDCPAAdversary.isPPT_iff
    (A : F.MasseyOmuraINDCPAAdversary) :
    A.IsPPT ↔
      IsPPTOn F.encMOChooseInput encMOINDCPAChooseOutput
          (fun x => A.choose x.secParam x.groupParameters) ∧
        IsPPTOn F.encMOGuessInput encBool
          (fun x => A.guess x.secParam x.groupParameters x.transcript x.state) :=
  Iff.rfl

/-- Single fresh-key two-message left-vs-right passive eavesdropper IND-CPA game: for challenge bit
`b`, encrypts `leftExp • g` (`b = false`) or `rightExp • g` (`b = true`) under one fresh session
key pair, returning `false` whenever either chosen exponent is `0` modulo `F.order d`. -/
noncomputable def masseyOmuraINDCPAGame (setup : ℕ → PMF F.Desc) (b : Bool)
    (A : F.MasseyOmuraINDCPAAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (A.choose n d)).bind fun out =>
      if out.leftExp % F.order d = 0 ∨ out.rightExp % F.order d = 0 then PMF.pure false
      else
        let k := cond b out.rightExp out.leftExp
        (ProbComp.eval (F.masseyOmuraTranscript n d
          (F.encode d ((k : ZMod (F.order d)) • F.generator d)))).bind fun t =>
          ProbComp.eval (A.guess n d t out.state)

/-- Single fresh-key passive eavesdropper IND-CPA security on the nonzero generator-exponent
interface `(k₀ • g, k₁ • g)`. -/
def MasseyOmuraINDCPA (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (F.masseyOmuraINDCPAGame setup false)
    (F.masseyOmuraINDCPAGame setup true) MasseyOmuraINDCPAAdversary.IsPPT

/-- Convert a two-message IND-CPA eavesdropper `A` into a single-message real-vs-random
eavesdropper selecting `leftExp` (`b = false`) or `rightExp` (`b = true`), and outputting `0`
whenever either exponent is `0` modulo `F.order d` so both worlds reject the exact same invalid
pairs. -/
noncomputable def indCpaToRealRandom (b : Bool) (A : F.MasseyOmuraINDCPAAdversary) :
    F.MasseyOmuraRealRandomAdversary where
  choose n d := do
    let out ← A.choose n d
    let invalid := decide (out.leftExp % F.order d = 0) || decide (out.rightExp % F.order d = 0)
    return ⟨if invalid then 0 else cond b out.rightExp out.leftExp, out.state⟩
  guess := A.guess

variable {F} in
/-- `indCpaToRealRandom` preserves uniform strict PPT. -/
theorem isPPT_indCpaToRealRandom (b : Bool) {A : F.MasseyOmuraINDCPAAdversary} (hA : A.IsPPT) :
    (F.indCpaToRealRandom b A).IsPPT := by
  unfold indCpaToRealRandom
  refine ⟨?_, hA.2⟩
  let encP := encProd F.encMOChooseInput encMOINDCPAChooseOutput
  have h0 : ComputableInPolyTime
      (fun x : F.MasseyOmuraChooseInput × MasseyOmuraINDCPAChooseOutput =>
        decide (x.2.leftExp % F.order x.1.groupParameters = 0)) encP encBool :=
    F.computableInPolyTime_decide_mod_order_eq_zero (by fun_prop) (by fun_prop)
  have h1 : ComputableInPolyTime
      (fun x : F.MasseyOmuraChooseInput × MasseyOmuraINDCPAChooseOutput =>
        decide (x.2.rightExp % F.order x.1.groupParameters = 0)) encP encBool :=
    F.computableInPolyTime_decide_mod_order_eq_zero (by fun_prop) (by fun_prop)
  have hinv : ComputableInPolyTime
      (fun x : F.MasseyOmuraChooseInput × MasseyOmuraINDCPAChooseOutput =>
        decide (x.2.leftExp % F.order x.1.groupParameters = 0) ||
          decide (x.2.rightExp % F.order x.1.groupParameters = 0)) encP encBool :=
    .of_enc_eq (ComputableInPolyTime.ite' h0 (ComputableInPolyTime.const true) h1) fun x => by
      cases decide (x.2.leftExp % F.order x.1.groupParameters = 0) <;> rfl
  have hsel : ComputableInPolyTime
      (fun x : F.MasseyOmuraChooseInput × MasseyOmuraINDCPAChooseOutput =>
        cond b x.2.rightExp x.2.leftExp) encP encNat := by
    cases b <;> dsimp only [cond] <;> fun_prop
  have hPost : ComputableInPolyTime
      (fun x : F.MasseyOmuraChooseInput × MasseyOmuraINDCPAChooseOutput =>
        MasseyOmuraChooseOutput.mk
          (if (decide (x.2.leftExp % F.order x.1.groupParameters = 0) ||
              decide (x.2.rightExp % F.order x.1.groupParameters = 0)) then 0
            else cond b x.2.rightExp x.2.leftExp) x.2.state)
      encP encMOChooseOutput :=
    encMOChooseOutput_mk_polyTime
      (ComputableInPolyTime.ite' hinv (ComputableInPolyTime.const 0) hsel) (by fun_prop)
  exact hA.1.bind_with hPost.isPPTOn

private lemma bind_indCpaToRealRandom_choose_guard (n : ℕ) (d : F.Desc) (b : Bool)
    (A : F.MasseyOmuraINDCPAAdversary) (cont : ℕ → List Bool → Game) :
    ((ProbComp.eval ((F.indCpaToRealRandom b A).choose n d)).bind fun out =>
      if out.plaintextExp % F.order d = 0 then PMF.pure false
      else cont out.plaintextExp out.state) =
    (ProbComp.eval (A.choose n d)).bind fun out =>
      if out.leftExp % F.order d = 0 ∨ out.rightExp % F.order d = 0 then PMF.pure false
      else cont (cond b out.rightExp out.leftExp) out.state := by
  simp only [indCpaToRealRandom, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  by_cases h : out.leftExp % F.order d = 0 ∨ out.rightExp % F.order d = 0
  · rcases h with h0 | h1
    · simp [h0]
    · simp [h1]
  · push Not at h
    cases b <;> simp [h.1, h.2]

private lemma masseyOmuraRealGame_indCpaToRealRandom (setup : ℕ → PMF F.Desc) (b : Bool)
    (A : F.MasseyOmuraINDCPAAdversary) (n : ℕ) :
    F.masseyOmuraRealGame setup (F.indCpaToRealRandom b A) n =
      F.masseyOmuraINDCPAGame setup b A n :=
  congrArg (PMF.bind (setup n)) (funext fun d =>
    F.bind_indCpaToRealRandom_choose_guard n d b A fun k st =>
      (ProbComp.eval (F.masseyOmuraTranscript n d
        (F.encode d ((k : ZMod (F.order d)) • F.generator d)))).bind fun t =>
        ProbComp.eval (A.guess n d t st))

private lemma masseyOmuraRandomGame_indCpaToRealRandom_eq (setup : ℕ → PMF F.Desc)
    (A : F.MasseyOmuraINDCPAAdversary) (n : ℕ) :
    F.masseyOmuraRandomGame setup (F.indCpaToRealRandom false A) n =
      F.masseyOmuraRandomGame setup (F.indCpaToRealRandom true A) n :=
  congrArg (PMF.bind (setup n)) (funext fun d =>
    let cont : ℕ → List Bool → Game := fun _ st =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₃ =>
            ProbComp.eval (A.guess n d
              ⟨F.encode d (u₁ • F.generator d),
               F.encode d (u₂ • F.generator d),
               F.encode d (u₃ • F.generator d)⟩ st)
    (F.bind_indCpaToRealRandom_choose_guard n d false A cont).trans
      (F.bind_indCpaToRealRandom_choose_guard n d true A cont).symm)

/-- **Quantitative single fresh-key two-message passive IND-CPA reduction to DDH**: when every
supported group at parameter `n` has order at least `m > 0`, the left-vs-right IND-CPA advantage on
the nonzero generator-exponent interface is bounded by the sum of the left and right DDH advantages
plus `4 / 2 ^ n + 4 / m`. -/
theorem advantage_masseyOmuraINDCPA_le (setup : ℕ → PMF F.Desc)
    (A : F.MasseyOmuraINDCPAAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage (F.masseyOmuraINDCPAGame setup false A n)
        (F.masseyOmuraINDCPAGame setup true A n) ≤
      Game.advantage (F.ddhRealGame setup (F.masseyOmuraToDDH (F.indCpaToRealRandom false A)) n)
        (F.ddhRandomGame setup (F.masseyOmuraToDDH (F.indCpaToRealRandom false A)) n) +
      Game.advantage (F.ddhRealGame setup (F.masseyOmuraToDDH (F.indCpaToRealRandom true A)) n)
        (F.ddhRandomGame setup (F.masseyOmuraToDDH (F.indCpaToRealRandom true A)) n) +
      (4 / 2 ^ n + 4 / m) := by
  have hL := F.advantage_masseyOmuraRealRandom_le setup (F.indCpaToRealRandom false A) n m hm0 hm
  have hR := F.advantage_masseyOmuraRealRandom_le setup (F.indCpaToRealRandom true A) n m hm0 hm
  rw [← F.masseyOmuraRealGame_indCpaToRealRandom setup false A n,
    ← F.masseyOmuraRealGame_indCpaToRealRandom setup true A n]
  calc Game.advantage (F.masseyOmuraRealGame setup (F.indCpaToRealRandom false A) n)
        (F.masseyOmuraRealGame setup (F.indCpaToRealRandom true A) n)
      ≤ Game.advantage (F.masseyOmuraRealGame setup (F.indCpaToRealRandom false A) n)
          (F.masseyOmuraRandomGame setup (F.indCpaToRealRandom false A) n) +
        Game.advantage (F.masseyOmuraRandomGame setup (F.indCpaToRealRandom false A) n)
          (F.masseyOmuraRealGame setup (F.indCpaToRealRandom true A) n) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage (F.masseyOmuraRealGame setup (F.indCpaToRealRandom false A) n)
          (F.masseyOmuraRandomGame setup (F.indCpaToRealRandom false A) n) +
        Game.advantage (F.masseyOmuraRealGame setup (F.indCpaToRealRandom true A) n)
          (F.masseyOmuraRandomGame setup (F.indCpaToRealRandom true A) n) := by
        rw [F.masseyOmuraRandomGame_indCpaToRealRandom_eq setup A n, Game.advantage_comm
          (F.masseyOmuraRandomGame setup (F.indCpaToRealRandom true A) n)]
    _ ≤ _ := add_le_add hL hR
    _ = _ := by ring

/-- **Single fresh-key passive eavesdropper IND-CPA security of Massey–Omura under DDH**: under
`F.DDH setup` (over the supplied setup law `setup`) with group order lower bound `m n > 0` such
that `1 / m n` is negligible, single fresh-key Massey–Omura transcripts on the nonzero
generator-exponent interface `(k₀ • g, k₁ • g)` are computationally indistinguishable. -/
theorem DDH.masseyOmura_indCpa {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.MasseyOmuraINDCPA setup := by
  intro A hA
  have hL := hDDH _ (isPPT_masseyOmuraToDDH (isPPT_indCpaToRealRandom false hA))
  have hR := hDDH _ (isPPT_masseyOmuraToDDH (isPPT_indCpaToRealRandom true hA))
  negligible using fun n => F.advantage_masseyOmuraINDCPA_le setup A n (m n) (hm0 n) (hm n)

/-! ### Necessity of excluding the identity plaintext (`m = 0`) -/

/-- Unrestricted two-message passive eavesdropper IND-CPA game that omits the `k % F.order d ≠ 0`
restriction and permits the identity plaintext `0`. -/
noncomputable def masseyOmuraINDCPAGameUnrestricted (setup : ℕ → PMF F.Desc) (b : Bool)
    (A : F.MasseyOmuraINDCPAAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (A.choose n d)).bind fun out =>
      let k := cond b out.rightExp out.leftExp
      (ProbComp.eval (F.masseyOmuraTranscript n d
        (F.encode d ((k : ZMod (F.order d)) • F.generator d)))).bind fun t =>
        ProbComp.eval (A.guess n d t out.state)

/-- Shared Phase-2 selector checking whether `pass1` equals the encoded group identity
`F.encode d 0`. -/
noncomputable def masseyOmuraZeroGuess :
    ℕ → F.Desc → Transcript (List Bool) → List Bool → ProbComp Bool :=
  fun _ d t _ => return decide (t.pass1 = F.encode d 0)

/-- `masseyOmuraZeroGuess` is uniform strict PPT on `F.encMOGuessInput`. -/
theorem isPPTOn_masseyOmuraZeroGuess :
    IsPPTOn F.encMOGuessInput encBool
      (fun x => F.masseyOmuraZeroGuess x.secParam x.groupParameters x.transcript x.state) :=
  (ComputableInPolyTime.decide_eq'
    (by fun_prop : ComputableInPolyTime
      (fun x : F.MasseyOmuraGuessInput => x.transcript.pass1) F.encMOGuessInput encBits)
    (by fun_prop : ComputableInPolyTime
      (fun x : F.MasseyOmuraGuessInput => F.encode x.groupParameters 0)
      F.encMOGuessInput encBits)).isPPTOn

/-- PPT adversary that exploits the identity fixed point `masseyOmuraRun_zero`: chooses `(0, 1)`
and checks whether `pass1` equals `F.encode d 0` via `masseyOmuraZeroGuess`. -/
noncomputable def masseyOmuraZeroDistinguisher : F.MasseyOmuraINDCPAAdversary where
  choose _ _ := return ⟨0, 1, []⟩
  guess := F.masseyOmuraZeroGuess

/-- `masseyOmuraZeroDistinguisher` is uniform strict PPT. -/
theorem isPPT_masseyOmuraZeroDistinguisher : F.masseyOmuraZeroDistinguisher.IsPPT :=
  ⟨(ComputableInPolyTime.const (MasseyOmuraINDCPAChooseOutput.mk 0 1 [])).isPPTOn,
    F.isPPTOn_masseyOmuraZeroGuess⟩

/-- Against the unrestricted game allowing `m = 0`, `masseyOmuraZeroDistinguisher` achieves exact
advantage `1` at every security parameter `n` and for every `setup`. -/
theorem advantage_masseyOmuraUnrestricted_zeroDistinguisher
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.advantage
        (F.masseyOmuraINDCPAGameUnrestricted setup false F.masseyOmuraZeroDistinguisher n)
        (F.masseyOmuraINDCPAGameUnrestricted setup true F.masseyOmuraZeroDistinguisher n) = 1 := by
  have hL : F.masseyOmuraINDCPAGameUnrestricted setup false F.masseyOmuraZeroDistinguisher n =
      PMF.pure true := by
    unfold masseyOmuraINDCPAGameUnrestricted masseyOmuraZeroDistinguisher masseyOmuraZeroGuess
    rw [← PMF.bind_const (setup n) (PMF.pure true)]
    refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
    simp only [ProbComp.eval_pure, PMF.pure_bind, Bool.cond_false, Nat.cast_zero, zero_smul,
      masseyOmuraTranscript, masseyOmuraSampleKeys, ProbComp.eval_bind, PMF.bind_bind]
    simp [F.masseyOmuraRun_zero]
  have hR : F.masseyOmuraINDCPAGameUnrestricted setup true F.masseyOmuraZeroDistinguisher n =
      PMF.pure false := by
    unfold masseyOmuraINDCPAGameUnrestricted masseyOmuraZeroDistinguisher masseyOmuraZeroGuess
    rw [← PMF.bind_const (setup n) (PMF.pure false)]
    refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
    simp only [ProbComp.eval_pure, PMF.pure_bind, Bool.cond_true, Nat.cast_one, one_smul]
    exact F.eval_masseyOmuraTranscript_decide_pass1_eq_zero n d (F.generator_ne_zero d)
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability]

/-- **Necessity of excluding `m = 0`**: the unrestricted IND-CPA game is broken by a strict-PPT
adversary for every `PrimeOrderGroupFamily` and every `setup`. -/
theorem not_masseyOmuraINDCPA_unrestricted (setup : ℕ → PMF F.Desc) :
    ¬ Game.Indistinguishable (F.masseyOmuraINDCPAGameUnrestricted setup false)
        (F.masseyOmuraINDCPAGameUnrestricted setup true) MasseyOmuraINDCPAAdversary.IsPPT := by
  intro h
  have hneg := h F.masseyOmuraZeroDistinguisher F.isPPT_masseyOmuraZeroDistinguisher
  simp_rw [F.advantage_masseyOmuraUnrestricted_zeroDistinguisher setup] at hneg
  exact not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0) hneg

end Cslib.Crypto.PrimeOrderGroupFamily
