/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ThresholdElGamal.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security for static-corruption threshold ElGamal

This module
-- upstream: candidate lifts the asymptotic `DDH → INDCPAOn` reduction in
`CslibFrontier.Crypto.Computational.ThresholdElGamal.Security` to explicit finite-control
`(tapes, states, steps, ε)` concrete bounds, proves the `< 1` threshold-slack regime, recovers
the asymptotic `INDCPAOn` / `INDCPA` theorems from finite-control DDH hypotheses, and certifies
concrete finite-control refutations for corruptions of size `≥ threshold`, `threshold = 0`, and
fixed-group schedules (`[BonehShoup2023]`, `[Shamir1979]`).
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete error bounds and the nontrivial `< 1` regime -/

/-- Statistical sampling slack of the ideal-exponent threshold ElGamal CPA game at threshold `t` and
security parameter `n`: `2 * ((t - 1) / 2 ^ n)`. -/
@[expose] noncomputable def thresholdElGamalIdealSlack (t n : ℕ) : ℝ≥0 :=
  2 * (((t - 1 : ℕ) : ℝ≥0) / 2 ^ n)

/-- Total statistical sampling slack between `Encryption.gameOn` for threshold ElGamal and the
two DDH hybrid hops at threshold `t ≥ 1` and security parameter `n`: `4 * t / 2 ^ n`. -/
@[expose] noncomputable def thresholdElGamalConcreteSlack (t n : ℕ) : ℝ≥0 :=
  4 * (t : ℝ≥0) / 2 ^ n

/-- Concrete distinguishing advantage bound for `thresholdElGamalCPAGameOn` when the DDH
distinguisher advantage is bounded by `ε n`. -/
@[expose] noncomputable def thresholdElGamalIdealError (ε : ℕ → ℝ≥0) (t n : ℕ) : ℝ≥0 :=
  2 * ε n + thresholdElGamalIdealSlack t n

/-- Concrete distinguishing advantage bound for `Encryption.gameOn` of threshold ElGamal when the
DDH distinguisher advantage is bounded by `ε n` at threshold `t ≥ 1`. -/
@[expose] noncomputable def thresholdElGamalConcreteError (ε : ℕ → ℝ≥0) (t n : ℕ) : ℝ≥0 :=
  2 * ε n + thresholdElGamalConcreteSlack t n

private theorem mul_natCast_div_two_pow_lt_one {k n : ℕ} (hk : k < 2 ^ n) :
    (k : ℝ≥0) / 2 ^ n < 1 := by
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast hk

/-- The ideal sampling slack `thresholdElGamalIdealSlack t n` is strictly below `1` whenever
`2 * (t - 1) < 2 ^ n`. -/
theorem thresholdElGamalIdealSlack_lt_one {t n : ℕ} (ht : 2 * (t - 1) < 2 ^ n) :
    thresholdElGamalIdealSlack t n < 1 := by
  have heq : thresholdElGamalIdealSlack t n = ((2 * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n := by
    simp [thresholdElGamalIdealSlack, mul_div_assoc]
  rw [heq]
  exact mul_natCast_div_two_pow_lt_one ht

/-- The concrete sampling slack `thresholdElGamalConcreteSlack t n` is strictly below `1` whenever
`4 * t < 2 ^ n`. -/
theorem thresholdElGamalConcreteSlack_lt_one {t n : ℕ} (ht : 4 * t < 2 ^ n) :
    thresholdElGamalConcreteSlack t n < 1 := by
  have heq : thresholdElGamalConcreteSlack t n = ((4 * t : ℕ) : ℝ≥0) / 2 ^ n := by
    simp [thresholdElGamalConcreteSlack]
  rw [heq]
  exact mul_natCast_div_two_pow_lt_one ht

/-- When `4 * t < 2 ^ n` and `2 * ε n < 1 - thresholdElGamalConcreteSlack t n`, the full concrete
threshold ElGamal advantage bound `thresholdElGamalConcreteError ε t n` is strictly below `1`. -/
theorem thresholdElGamalConcreteError_lt_one {ε : ℕ → ℝ≥0} {t n : ℕ}
    (ht : 4 * t < 2 ^ n) (hε : 2 * ε n < 1 - thresholdElGamalConcreteSlack t n) :
    thresholdElGamalConcreteError ε t n < 1 := by
  have hsl : thresholdElGamalConcreteSlack t n < 1 := thresholdElGamalConcreteSlack_lt_one ht
  exact lt_tsub_iff_right.mp hε

private theorem slack_four_hop_eq {t n : ℕ} (ht1 : 1 ≤ t) :
    ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + thresholdElGamalIdealSlack t n +
      ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n = thresholdElGamalConcreteSlack t n := by
  have htEq : 2 * (t + 1) + 2 * (t - 1) = 4 * t := by omega
  calc ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 2 * (((t - 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((t + 1 : ℕ) : ℝ≥0) / 2 ^ n
      = ((2 * (t + 1) + 2 * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n := by
          push_cast; ring
    _ = thresholdElGamalConcreteSlack t n := by
          rw [htEq]; simp [thresholdElGamalConcreteSlack]

/-! ## Finite-control timing of the DDH reduction -/

/-- Explicit finite-control profile obtained by composing the threshold share-exponent sampler with
the two-stage wrapper running `adversary.choose` and `adversary.guess`. -/
@[expose] def thresholdControlProfile (kSamp sSamp cSamp dSamp kWrap sWrap cWrap dWrap : ℕ)
    (B : StageControlProfile) : ControlProfile :=
  samplePrepareControlProfile kSamp sSamp cSamp dSamp
    (twoStageWrapperControlProfile kWrap sWrap cWrap dWrap B)

/-- Polynomial closure of `thresholdControlProfile`: polynomial bounds on `B.choose.profile` and
`B.guess.profile` yield a polynomially bounded profile for the DDH distinguisher. -/
theorem polynomiallyBounded_thresholdControlProfile {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ}
    {B : StageControlProfile} (hChoose : PolynomiallyBounded B.choose.profile)
    (hGuess : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B).profile :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_twoStageWrapperSteps hChoose hGuess)

private theorem exists_twoStageWrapper_for_thresholdElGamal {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) (bit : Bool) :
    ∃ kWrap sWrap cWrap dWrap : ℕ, 1 ≤ cWrap ∧ 1 ≤ dWrap ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile),
        WithinStageControl encMsg n B adversary →
        WithinControlProfile (encProd F.encDDHInput (encList encNat)) encBool n
          (twoStageWrapperControlProfile kWrap sWrap cWrap dWrap B)
          (fun q => do
            let viewWord := encAdversaryView F.Desc F.encDesc
              (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
                (corrupt q.1.secParam) q.1.leftPublic q.2)
            let choice ← adversary.choose q.1.secParam viewWord
            if valid q.1.secParam viewWord choice.msg₀ choice.msg₁ then
              let m := if bit then choice.msg₁ else choice.msg₀
              let ct : Ciphertext := ⟨F.encode q.1.groupParameters q.1.rightPublic,
                F.add (q.1.groupParameters, F.encode q.1.groupParameters q.1.candidateShared,
                  encodeMsg q.1.groupParameters m)⟩
              adversary.guess q.1.secParam choice.state (encCiphertext ct)
            else
              pure false) := by
  let viewFn (q : F.DDHInput × List ℕ) : List Bool :=
    encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
        (corrupt q.1.secParam) q.1.leftPublic q.2)
  have _ := @F.encDDHInput_secParam_polyTime
  have _ := @F.encDDHInput_groupParameters_polyTime
  have _ := @F.encDDHInput_leftPublic_polyTime
  have _ := @F.encDDHInput_rightPublic_polyTime
  have _ := @F.encDDHInput_candidateShared_polyTime
  have hview : ComputableInPolyTime viewFn (encProd F.encDDHInput (encList encNat)) encBits :=
    (computableInPolyTime_simulateViewFromExps F (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).encoding_comp
  have _ := hview
  let prepChoose : F.DDHInput × List ℕ → ℕ × List Bool := fun q => (q.1.secParam, viewFn q)
  let glue : (F.DDHInput × List ℕ) × ChoiceOut Msg → ProbComp Unit := fun _ => pure ()
  let prepGuess : ((F.DDHInput × List ℕ) × ChoiceOut Msg) × Unit →
      ℕ × List Bool × List Bool := fun ⟨⟨q, choice⟩, _⟩ =>
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct : Ciphertext := ⟨F.encode q.1.groupParameters q.1.rightPublic,
      F.add (q.1.groupParameters, F.encode q.1.groupParameters q.1.candidateShared,
        encodeMsg q.1.groupParameters m)⟩
    (q.1.secParam, choice.state, encCiphertext ct)
  let post : (((F.DDHInput × List ℕ) × ChoiceOut Msg) × Unit) × Bool → Bool :=
    fun ⟨⟨⟨q, choice⟩, _⟩, b⟩ =>
      if valid q.1.secParam (viewFn q) choice.msg₀ choice.msg₁ then b else false
  obtain ⟨kW, sW, cW, dW, hcW, hdW, hwrap⟩ :=
    exists_twoStageWrapper_controlTime (encX := encProd F.encDDHInput (encList encNat))
      (encΓ := encUnit) (encOut := encBool) (encMsg := encMsg)
      (prepChoose := prepChoose) (glue := glue) (prepGuess := prepGuess) (post := post)
      (by realize_ppt [prepChoose]) (by realize_ppt [glue])
      (by realize_ppt [prepGuess]) (by realize_ppt [post])
  refine ⟨kW, sW, cW, dW, hcW, hdW, fun n adversary B hB => ?_⟩
  refine ComputesInControlTimeOn.congr (hwrap n adversary B hB) fun q => ?_
  simp only [prepChoose, glue, prepGuess, post, viewFn, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  congr 1
  funext choice
  split_ifs <;> simp [ProbComp.eval_pure, PMF.bind_const]

/-- **Uniform finite-control timing of `thresholdToDDHDistinguisher`.** Fixed reduction overhead
constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` lift every `WithinStageControl` threshold ElGamal
adversary (for both challenge bits `false` and `true`) into `F.WithinDDHControl` under
`thresholdControlProfile`. -/
theorem exists_withinControlProfile_thresholdToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        F.WithinDDHControl n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit) := by
  obtain ⟨kF, sF, cF, dF, hcF, hdF, hWF⟩ :=
    exists_twoStageWrapper_for_thresholdElGamal (F := F) hp hc hvalid hencMsg false
  obtain ⟨kT, sT, cT, dT, hcT, hdT, hWT⟩ :=
    exists_twoStageWrapper_for_thresholdElGamal (F := F) hp hc hvalid hencMsg true
  let k₂ := max kF kT
  let s₂ := max sF sT
  let c₂ := max cF cT
  let d₂ := max dF dT
  have _ := @F.encDDHInput_secParam_polyTime
  have _ := @F.encDDHInput_groupParameters_polyTime
  have _ := encThresholdParams_threshold_polyTime hp
  let samp : F.DDHInput → ProbComp (List ℕ) := fun x =>
    OracleComp.replicate ((params x.secParam).threshold - 1)
      (F.sampleExp x.secParam x.groupParameters)
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hSP⟩ :=
    exists_withinControlProfile_samplePrepare (samp := samp) (prep := id)
      (by realize_ppt) (ComputableInPolyTime.of_eq (f := id) (encIn := _) fun _ => rfl)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, le_trans hcF (le_max_left cF cT),
    le_trans hdF (le_max_left dF dT), fun n adversary B bit hB => ?_⟩
  have hinner :
      WithinControlProfile (encProd F.encDDHInput (encList encNat)) encBool n
        (twoStageWrapperControlProfile k₂ s₂ c₂ d₂ B)
        (fun q => do
          let viewWord := encAdversaryView F.Desc F.encDesc
            (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
              (corrupt q.1.secParam) q.1.leftPublic q.2)
          let choice ← adversary.choose q.1.secParam viewWord
          if valid q.1.secParam viewWord choice.msg₀ choice.msg₁ then
            let m := if bit then choice.msg₁ else choice.msg₀
            let ct : Ciphertext := ⟨F.encode q.1.groupParameters q.1.rightPublic,
              F.add (q.1.groupParameters, F.encode q.1.groupParameters q.1.candidateShared,
                encodeMsg q.1.groupParameters m)⟩
            adversary.guess q.1.secParam choice.state (encCiphertext ct)
          else
            pure false) := by
    cases bit
    · exact (hWF n adversary B hB).mono
        (by dsimp [twoStageWrapperControlProfile, k₂]; omega)
        (by dsimp [twoStageWrapperControlProfile, s₂]; omega)
        fun _ => twoStageWrapperSteps_le (le_max_left cF cT) (le_max_left dF dT)
          (fun _ => le_rfl) (fun _ => le_rfl) _
    · exact (hWT n adversary B hB).mono
        (by dsimp [twoStageWrapperControlProfile, k₂]; omega)
        (by dsimp [twoStageWrapperControlProfile, s₂]; omega)
        fun _ => twoStageWrapperSteps_le (le_max_right cF cT) (le_max_right dF dT)
          (fun _ => le_rfl) (fun _ => le_rfl) _
  exact (hSP n (twoStageWrapperControlProfile k₂ s₂ c₂ d₂ B) _ hinner).congr fun x => by
    simp only [samp, id_eq, ProbComp.eval_bind, thresholdToDDHDistinguisher]

end Cslib.Crypto.ThresholdElGamal

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption Cslib.Crypto.ThresholdElGamal Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete IND-CPA bounds and asymptotic recovery -/

/-- **Concrete finite-control ideal-game IND-CPA bound** for threshold ElGamal under `setup`: any
finite-control DDH advantage bound `ε` on `thresholdControlProfile ... B` bounds the distinguishing
advantage of `thresholdElGamalCPAGameOn` for every `WithinStageControl` adversary within `B` by
`2 * ε (...) n + 2 * ((threshold - 1) / 2 ^ n)`. -/
theorem indcpaControlWithin_thresholdElGamalCPAGameOn {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (ε : ControlProfile → ℕ → ℝ≥0)
    (hDDH : ∀ (B' : ControlProfile) (n : ℕ) (D : F.DDHDistinguisher),
      F.WithinDDHControl n B' D →
      Game.advantage (F.ddhRealGame setup D n) (F.ddhRandomGame setup D n) ≤ ε B' n)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid)
    (hpValid : ∀ n, ∀ d ∈ (setup n).support, (params n).Valid F d)
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (adversary : AdversaryOf Msg) (B : StageControlProfile) (n : ℕ),
        WithinStageControl encMsg n B adversary →
        Game.advantage
            (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
            (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) ≤
          thresholdElGamalIdealError
            (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hwrap⟩ :=
    exists_withinControlProfile_thresholdToDDHDistinguisher (F := F) hp hc hvalid hencMsg
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun adversary B n hB => ?_⟩
  have h0 := hDDH _ n _ (hwrap n adversary B false hB)
  have h1 := hDDH _ n _ (hwrap n adversary B true hB)
  have hmain := advantage_thresholdElGamalCPAGameOn_le_ideal F valid encodeMsg setup params corrupt
    adversary n (hpValid n) (hnodup n) (hbound n) (hle n) hsound
  refine hmain.trans ?_
  calc _ ≤ ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) n +
          ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) n +
          2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
        add_le_add (add_le_add h0 h1) le_rfl
    _ = thresholdElGamalIdealError
          (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
        simp [thresholdElGamalIdealError, thresholdElGamalIdealSlack, two_mul]

/-- **Concrete finite-control IND-CPA bound** for strict-PPT threshold ElGamal
`(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)` under fixed schedule `d : ℕ → F.Desc`:
every `WithinStageControl` adversary running in `(B.choose, B.guess)` has advantage at most
`2 * ε (thresholdControlProfile ... B) n + 4 * threshold / 2 ^ n`. -/
theorem indcpaControlWithin_thresholdElGamal {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (ε : ControlProfile → ℕ → ℝ≥0)
    (hDDH : ∀ (B' : ControlProfile) (n : ℕ) (D : F.DDHDistinguisher),
      F.WithinDDHControl n B' D →
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m)) D n)
        (F.ddhRandomGame (fun m => PMF.pure (d m)) D n) ≤ ε B' n)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (adversary : AdversaryOf Msg) (B : StageControlProfile) (n : ℕ),
        WithinStageControl encMsg n B adversary →
        Game.advantage
            (ProbComp.eval (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
              (thresholdElGamalEncryptProb F encodeMsg d) adversary false n))
            (ProbComp.eval (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
              (thresholdElGamalEncryptProb F encodeMsg d) adversary true n)) ≤
          thresholdElGamalConcreteError
            (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmid⟩ :=
    indcpaControlWithin_thresholdElGamalCPAGameOn ε hDDH hp hc hvalid hencMsg hsound
      (fun n _ hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; exact hpValid n)
      hnodup hbound hle
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun adversary B n hB => ?_⟩
  have h4 := Game.advantage_four_hop_le
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary false n
      (hpValid n).1)
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary true n
      (hpValid n).1)
  have hle4 :
      (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        Game.advantage
          (thresholdElGamalCPAGameOn F valid encodeMsg (fun m => PMF.pure (d m)) params corrupt
            adversary false n)
          (thresholdElGamalCPAGameOn F valid encodeMsg (fun m => PMF.pure (d m)) params corrupt
            adversary true n) +
        (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n ≤
      thresholdElGamalConcreteError
        (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
    calc _ ≤ (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            thresholdElGamalIdealError
              (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n +
            (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n :=
          add_le_add (add_le_add le_rfl (hmid adversary B n hB)) le_rfl
      _ = 2 * ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) n +
            ((((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n +
              thresholdElGamalIdealSlack (params n).threshold n +
              (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
          simp only [thresholdElGamalIdealError]; ring
      _ = thresholdElGamalConcreteError
            (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
          rw [slack_four_hop_eq (hpValid n).1]; rfl
  exact h4.trans hle4

/-- Bit-message specialization of `indcpaControlWithin_thresholdElGamal` using `F.encodeBit`. -/
theorem indcpaControlWithin_thresholdElGamalBit {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (ε : ControlProfile → ℕ → ℝ≥0)
    (hDDH : ∀ (B' : ControlProfile) (n : ℕ) (D : F.DDHDistinguisher),
      F.WithinDDHControl n B' D →
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m)) D n)
        (F.ddhRandomGame (fun m => PMF.pure (d m)) D n) ≤ ε B' n)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (adversary : Adversary) (B : StageControlProfile) (n : ℕ),
        WithinStageControl encBool n B adversary →
        Game.advantage
            (ProbComp.eval (game (thresholdElGamalKeyGenProb F d params corrupt)
              (thresholdElGamalEncryptProb F F.encodeBit d) adversary false n))
            (ProbComp.eval (game (thresholdElGamalKeyGenProb F d params corrupt)
              (thresholdElGamalEncryptProb F F.encodeBit d) adversary true n)) ≤
          thresholdElGamalConcreteError
            (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n :=
  indcpaControlWithin_thresholdElGamal ε hDDH hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

/-- **Asymptotic recovery (`INDCPAOn`)** from uniform finite-control DDH bounds: whenever every
polynomially bounded `ControlProfile` admits negligible DDH advantage along `d`, threshold ElGamal
satisfies `Encryption.INDCPAOn`. -/
theorem indcpaOn_thresholdElGamal_of_controlWithin {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : ∃ ε : ControlProfile → ℕ → ℝ≥0,
      (∀ (B' : ControlProfile) (n : ℕ) (D : F.DDHDistinguisher),
        F.WithinDDHControl n B' D →
        Game.advantage
          (F.ddhRealGame (fun m => PMF.pure (d m)) D n)
          (F.ddhRandomGame (fun m => PMF.pure (d m)) D n) ≤ ε B' n) ∧
      (∀ B' : ControlProfile, PolynomiallyBounded B'.profile → Negligible (ε B')))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn valid encMsg
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F encodeMsg d) := by
  obtain ⟨ε, hεBound, hεNeg⟩ := hDDH
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hctrl⟩ :=
    indcpaControlWithin_thresholdElGamal ε hεBound hp hc hvalid hsound hencMsg
      hpValid hnodup hbound hle
  have hpb : PolynomiallyBounded fun n => 4 * (params n).threshold :=
    (by realize_ppt :
      ComputableInPolyTime (fun n => 4 * (params n).threshold)
        encUnary encUnary).polynomiallyBounded
  have hslack : Negligible fun n => thresholdElGamalConcreteSlack (params n).threshold n := by
    simpa [thresholdElGamalConcreteSlack, mul_div_assoc] using
      PolynomiallyBounded.negligible_div_two_pow hpb
  intro adversary hA
  obtain ⟨B, hBc, hBg, hBA⟩ := hA.exists_withinStageControl
  have hDDHNeg : Negligible (ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) :=
    hεNeg _ (polynomiallyBounded_thresholdControlProfile hBc hBg)
  have hMainNeg :
      Negligible fun n => 2 * ε (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) n :=
    hDDHNeg.const_mul 2
  negligible using fun n => by
    simpa [thresholdElGamalConcreteError] using hctrl adversary B n (hBA n)

/-- Bit-message asymptotic recovery (`INDCPA`) from uniform finite-control DDH bounds. -/
theorem indcpa_thresholdElGamalBit_of_controlWithin {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : ∃ ε : ControlProfile → ℕ → ℝ≥0,
      (∀ (B' : ControlProfile) (n : ℕ) (D : F.DDHDistinguisher),
        F.WithinDDHControl n B' D →
        Game.advantage
          (F.ddhRealGame (fun m => PMF.pure (d m)) D n)
          (F.ddhRandomGame (fun m => PMF.pure (d m)) D n) ≤ ε B' n) ∧
      (∀ B' : ControlProfile, PolynomiallyBounded B'.profile → Negligible (ε B')))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPA
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F F.encodeBit d) :=
  indcpaOn_thresholdElGamal_of_controlWithin hDDH hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete sharpness and finite-control refutations -/

/-- **Concrete coalition sharpness**: for every `F : DecodablePrimeOrderGroupFamily`,
polynomial-time group schedule `d`, parameters `params`, and `corrupt`, there is a fixed
polynomially bounded `StageControlProfile` `B` realizing `corruptCoalitionBitAdversary` such that
at any `n` with `(params n).Valid` and `(params n).threshold ≤ (corrupt n).length`, its
distinguishing advantage equals `1`. -/
theorem exists_withinStageControl_corruptThreshold_advantage_eq_one
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∃ adversary : Adversary, (∀ n, WithinStageControl encBool n B adversary) ∧
        ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n) →
          (corrupt n).Nodup → (∀ i ∈ corrupt n, i < (params n).numParties) →
          (params n).threshold ≤ (corrupt n).length →
          Game.advantage
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
              (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
                F.toPrimeOrderGroupFamily.encodeBit d) adversary false n))
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
              (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
                F.toPrimeOrderGroupFamily.encodeBit d) adversary true n)) = 1 := by
  obtain ⟨B, hBc, hBg, hBA⟩ :=
    (isPPT_corruptCoalitionBitAdversary F hd).exists_withinStageControl
  exact ⟨B, hBc, hBg, corruptCoalitionBitAdversary F d, hBA,
    fun n hvalid hnodup hbound hsize =>
      advantage_corruptCoalitionBitAdversary_eq_one F d params corrupt n
        hvalid hnodup hbound hsize⟩

/-- **Concrete refutation at `threshold ≤ |corrupt|`:** no uniform finite-control security bound
`ε < 1` at `n` can hold across all `WithinStageControl` adversaries when at least `threshold`
parties are corrupted. -/
theorem not_indcpaControlWithin_corruptThreshold (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    {n : ℕ} (hvalid : (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : (corrupt n).Nodup) (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hsize : (params n).threshold ≤ (corrupt n).length)
    {ε : StageControlProfile → ℕ → ℝ≥0}
    (hε : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile → ε B n < 1) :
    ¬ ∀ (adversary : Adversary) (B : StageControlProfile),
      WithinStageControl encBool n B adversary →
      Game.advantage
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
            (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
              F.toPrimeOrderGroupFamily.encodeBit d) adversary false n))
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
            (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
              F.toPrimeOrderGroupFamily.encodeBit d) adversary true n)) ≤ ε B n := by
  intro hAll
  obtain ⟨B, hBc, hBg, adv, hBA, hadv⟩ :=
    exists_withinStageControl_corruptThreshold_advantage_eq_one F hd params corrupt
  have hle := hAll adv B (hBA n)
  rw [hadv n hvalid hnodup hbound hsize] at hle
  exact absurd (hle.trans_lt (hε B hBc hBg)) (lt_irrefl 1)

/-- **Concrete `threshold = 0` sharpness**: when `params₀.threshold = 0`, `zeroSecretBitAdversary`
has a uniform polynomially bounded `StageControlProfile` achieving advantage `1` at every `n`. -/
theorem exists_withinStageControl_threshold_zero_advantage_eq_one (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ)
    (ht0 : params₀.threshold = 0) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∃ adversary : Adversary, (∀ n, WithinStageControl encBool n B adversary) ∧
        ∀ n, Game.advantage
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary false n))
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary true n)) = 1 := by
  obtain ⟨B, hBc, hBg, hBA⟩ := (isPPT_zeroSecretBitAdversary F d₀).exists_withinStageControl
  exact ⟨B, hBc, hBg, zeroSecretBitAdversary F d₀, hBA,
    fun n => advantage_zeroSecret_threshold_zero_eq_one F d₀ params₀ corrupt₀ ht0 n⟩

/-- **Concrete refutation at `threshold = 0`:** no uniform finite-control security bound
`ε < 1` at `n` can hold when `params₀.threshold = 0`. -/
theorem not_indcpaControlWithin_threshold_zero (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ)
    (ht0 : params₀.threshold = 0) (n : ℕ) {ε : StageControlProfile → ℕ → ℝ≥0}
    (hε : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile → ε B n < 1) :
    ¬ ∀ (adversary : Adversary) (B : StageControlProfile),
      WithinStageControl encBool n B adversary →
      Game.advantage
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary false n))
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary true n)) ≤
          ε B n := by
  intro hAll
  obtain ⟨B, hBc, hBg, adv, hBA, hadv⟩ :=
    exists_withinStageControl_threshold_zero_advantage_eq_one F d₀ params₀ corrupt₀ ht0
  have hle := hAll adv B (hBA n)
  rw [hadv n] at hle
  exact absurd (hle.trans_lt (hε B hBc hBg)) (lt_irrefl 1)

/-- **Concrete fixed-group sharpness**: for every fixed `d₀` and constant `params₀` with
`1 ≤ params₀.threshold`, `zeroSecretBitAdversary` runs in a uniform polynomially bounded
`StageControlProfile` with advantage at least `(F.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n`. -/
theorem exists_withinStageControl_const_advantage_ge (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ)
    (ht1 : 1 ≤ params₀.threshold) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∃ adversary : Adversary, (∀ n, WithinStageControl encBool n B adversary) ∧
        ∀ n, (F.order d₀ : ℝ≥0)⁻¹ ≤
          Game.advantage
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
              (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary false n))
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
              (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary true n)) +
          (1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B, hBc, hBg, hBA⟩ := (isPPT_zeroSecretBitAdversary F d₀).exists_withinStageControl
  exact ⟨B, hBc, hBg, zeroSecretBitAdversary F d₀, hBA,
    fun n => inv_order_le_advantage_zeroSecret_add F d₀ params₀ corrupt₀ ht1 n⟩

/-- **Concrete fixed-group refutation:** for fixed `d₀` and `1 ≤ params₀.threshold`, no uniform
finite-control bound `ε B n` with `ε B n + 1 / 2 ^ n < (F.order d₀ : ℝ≥0)⁻¹` can hold at `n`. -/
theorem not_indcpaControlWithin_const_lt (F : PrimeOrderGroupFamily)
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ)
    (ht1 : 1 ≤ params₀.threshold) (n : ℕ) {ε : StageControlProfile → ℕ → ℝ≥0}
    (hε : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ε B n + (1 : ℝ≥0) / 2 ^ n < (F.order d₀ : ℝ≥0)⁻¹) :
    ¬ ∀ (adversary : Adversary) (B : StageControlProfile),
      WithinStageControl encBool n B adversary →
      Game.advantage
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary false n))
          (ProbComp.eval (game
            (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
            (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) adversary true n)) ≤
          ε B n := by
  intro hAll
  obtain ⟨B, hBc, hBg, adv, hBA, hadv⟩ :=
    exists_withinStageControl_const_advantage_ge F d₀ params₀ corrupt₀ ht1
  have hle := add_le_add (hAll adv B (hBA n)) (le_refl ((1 : ℝ≥0) / 2 ^ n))
  exact absurd ((hadv n).trans hle |>.trans_lt (hε B hBc hBg)) (lt_irrefl _)

end Cslib.Crypto.ThresholdElGamal
