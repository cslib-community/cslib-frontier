/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sakai–Ohgishi–Kasahara non-interactive identity-based key exchange (SOK-NIKE)

This module formalizes the Sakai–Ohgishi–Kasahara pairing-based identity non-interactive key
exchange (SOK-NIKE) protocol (`[SakaiOhgishiKasahara2000]`; `[BonehShoup2023]`, Version 0.6,
Exercise 15.20, printed p. 679 / PDF p. 695) directly over a `PairingGroupFamily` and integrates
it with `Cslib.Crypto.KeyExchange` and `PairingGroupFamily.DecisionBDH`:

1. **Key extraction and non-interactive derivation:** Over a pairing `P.pair d : G₀ →ₗ G₁ →ₗ GT`,
   KGC private keys `sokExtractLeft` (`msk • hA`) and `sokExtractRight` (`msk • hB`) yield equal
   non-interactive shared keys `sokDeriveLeft` and `sokDeriveRight`
   (`sokDeriveLeft_eq_sokDeriveRight`), equal to `msk • P.pair d hA hB`. For mutual asymmetric
   sessions, `sokDeriveSym` is symmetric under swapping parties (`sokDeriveSym_comm`). When
   `hA, hB` pair non-trivially, uniform `msk` (or uniform peer share when `msk ≠ 0` and `hA ≠ 0`)
   induces the uniform distribution on `GT` (`map_sokDeriveLeft_msk_uniform`,
   `map_sokDeriveLeft_peer_uniform`).
2. **Passive eavesdropper security (`Cslib.Crypto.KeyExchange` + `DecisionBDH`):** Packages the
   public KGC pair `(α • g₀, α • g₁)` and fresh identity group shares `(β • g₀, γ • g₁)` as
   `SOKTranscript`, with both the exact-uniform `sokKeyExchange` and the uniform strict PPT
   fair-coin execution `sokExecutionProb` / `sokKeyExchangeProb` (`isPPTOn_sokExecutionProb`,
   `sokKeyExchangeProb_correct`). Under `PairingGroupFamily.DecisionBDH` (`[BonehShoup2023]`,
   Attack Game 15.8 / Definition 15.12, pp. 649–650), no uniform strict PPT eavesdropper
   distinguishes the derived shared key from a uniform element of `GT`
   (`DecisionBDH.sokKeyExchangeProb_eavSecure`), with explicit `6 / 2 ^ n` sampling loss
   (`advantage_eavGame_sokKeyExchangeProb_le`).

## Scope

* `DecisionBDH.sokKeyExchangeProb_eavSecure` formalizes passive single-session eavesdropper
  indistinguishability (`KeyExchange.EavSecure`, `[KatzLindell2020]`, Section 11.3, Definition
  11.1, p. 392) for two independently sampled uncorrupted identity shares `(β • g₀, γ • g₁)`.
* Adaptive multi-party ID-NIKE adversaries with private-key `Extract` queries for corrupted
  identities, `Reveal` session-key queries, and programmable random-oracle modeling of `H₀, H₁`
  remain out of scope and tracked in #5739 and #4894.
* `[BonehShoup2023]` and `[KatzLindell2020]` locators follow locally checked sources;
  `[SakaiOhgishiKasahara2000]` is cited for scheme attribution only without locally verified SCIS
  2000 section, theorem, or page locators.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.sokExtractLeft`,
  `Cslib.Crypto.PairingGroupFamily.sokExtractRight`,
  `Cslib.Crypto.PairingGroupFamily.sokDeriveLeft`,
  `Cslib.Crypto.PairingGroupFamily.sokDeriveRight`,
  `Cslib.Crypto.PairingGroupFamily.sokDeriveSym`: pairing-group key extraction and derivation.
* `Cslib.Crypto.PairingGroupFamily.SOKTranscript`,
  `Cslib.Crypto.PairingGroupFamily.encSOKTranscript`,
  `Cslib.Crypto.PairingGroupFamily.SOKKey`, `Cslib.Crypto.PairingGroupFamily.encSOKKey`:
  passive SOK transcript and shared-key word encodings.
* `Cslib.Crypto.PairingGroupFamily.sokExecution`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchange`,
  `Cslib.Crypto.PairingGroupFamily.sokExecutionProb`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb`,
  `Cslib.Crypto.PairingGroupFamily.sokIdealKey`: ideal-sampling and fair-coin SOK `KeyExchange`
  protocols and target-group ideal key.
* `Cslib.Crypto.PairingGroupFamily.sokEavToDBDH`: reduction from passive SOK eavesdropping to
  `DecisionBDH`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.sokDeriveLeft_eq_sokDeriveRight`,
  `Cslib.Crypto.PairingGroupFamily.sokDeriveSym_comm`: non-interactive ordered and symmetric
  key agreement.
* `Cslib.Crypto.PairingGroupFamily.map_sokDeriveLeft_msk_uniform`,
  `Cslib.Crypto.PairingGroupFamily.map_sokDeriveLeft_peer_uniform`: prime-order key uniformity in
  `GT` over uniform master secret or uniform peer share.
* `Cslib.Crypto.PairingGroupFamily.isPPTOn_sokExecutionProb`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchange_correct`,
  `Cslib.Crypto.PairingGroupFamily.sokKeyExchangeProb_correct`: uniform strict PPT honest
  execution and correctness.
* `Cslib.Crypto.PairingGroupFamily.isPPT_sokEavToDBDH`,
  `Cslib.Crypto.PairingGroupFamily.advantage_bind_sokKeyExchangeProb_le`,
  `Cslib.Crypto.PairingGroupFamily.advantage_eavGame_sokKeyExchangeProb_le`,
  `Cslib.Crypto.PairingGroupFamily.DecisionBDH.sokKeyExchangeProb_eavSecure`: concrete and
  asymptotic passive `KeyExchange.EavSecure` security under `DecisionBDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.4–15.5 (Attack Game 15.8 & Definition 15.12,
  pp. 649–650; Exercise 15.20, printed p. 679 / PDF p. 695).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 11.3 (Definition 11.1, p. 392).
* `[SakaiOhgishiKasahara2000]` R. Sakai, K. Ohgishi, and M. Kasahara, *Cryptosystems Based on
  Pairing*, SCIS 2000.
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability KeyExchange Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable (P : PairingGroupFamily)

/-! ### 1. Core SOK extraction, key derivation, and prime-order uniformity -/

/-- Left-group KGC private-key extraction `msk • h` in `P.G₀`. -/
@[expose] def sokExtractLeft {d : P.G₀.Desc} (msk : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) :
    P.G₀.Carrier d :=
  msk • h

/-- Right-group KGC private-key extraction `msk • h` in `P.G₁`. -/
@[expose] def sokExtractRight {d : P.G₀.Desc} (msk : ZMod (P.G₀.order d))
    (h : P.G₁.Carrier d) : P.G₁.Carrier d :=
  msk • h

/-- Ordered left-party SOK shared-key derivation `P.pair d skA hB`. -/
@[expose] def sokDeriveLeft {d : P.G₀.Desc} (skA : P.G₀.Carrier d) (hB : P.G₁.Carrier d) :
    P.GT.Carrier d :=
  P.pair d skA hB

/-- Ordered right-party SOK shared-key derivation `P.pair d hA skB`. -/
@[expose] def sokDeriveRight {d : P.G₀.Desc} (hA : P.G₀.Carrier d) (skB : P.G₁.Carrier d) :
    P.GT.Carrier d :=
  P.pair d hA skB

/-- Unordered mutual SOK shared-key derivation `P.pair d skA₀ hB₁ + P.pair d hB₀ skA₁` for dual
private keys `(skA₀, skA₁) = (msk • hA₀, msk • hA₁)`. -/
@[expose] def sokDeriveSym {d : P.G₀.Desc} (skA₀ : P.G₀.Carrier d) (skA₁ : P.G₁.Carrier d)
    (hB₀ : P.G₀.Carrier d) (hB₁ : P.G₁.Carrier d) : P.GT.Carrier d :=
  P.pair d skA₀ hB₁ + P.pair d hB₀ skA₁

/-- **Ordered SOK key agreement**: left and right derivations agree and equal
`msk • P.pair d hA hB`. -/
theorem sokDeriveLeft_eq_sokDeriveRight {d : P.G₀.Desc} (msk : ZMod (P.G₀.order d))
    (hA : P.G₀.Carrier d) (hB : P.G₁.Carrier d) :
    P.sokDeriveLeft (P.sokExtractLeft msk hA) hB =
      P.sokDeriveRight hA (P.sokExtractRight msk hB) := by
  simp only [sokDeriveLeft, sokDeriveRight, sokExtractLeft, sokExtractRight, map_smul,
    LinearMap.smul_apply]

/-- **Unordered symmetric SOK agreement**: `sokDeriveSym` is invariant under swapping parties. -/
theorem sokDeriveSym_comm {d : P.G₀.Desc} (msk : ZMod (P.G₀.order d))
    (hA₀ hB₀ : P.G₀.Carrier d) (hA₁ hB₁ : P.G₁.Carrier d) :
    P.sokDeriveSym (P.sokExtractLeft msk hA₀) (P.sokExtractRight msk hA₁) hB₀ hB₁ =
      P.sokDeriveSym (P.sokExtractLeft msk hB₀) (P.sokExtractRight msk hB₁) hA₀ hA₁ := by
  simp only [sokDeriveSym, sokExtractLeft, sokExtractRight, map_smul, LinearMap.smul_apply,
    add_comm]

/-- **Key uniformity over a uniform master secret**: whenever `P.pair d hA hB ≠ 0`, a uniform
master secret induces the uniform key distribution on `P.GT.Carrier d`. -/
theorem map_sokDeriveLeft_msk_uniform {d : P.G₀.Desc} {hA : P.G₀.Carrier d}
    {hB : P.G₁.Carrier d} (hp : P.pair d hA hB ≠ 0) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        (fun msk => P.sokDeriveLeft (P.sokExtractLeft msk hA) hB) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        (fun z => z • P.GT.generator d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨(c : ZMod (P.G₀.order d)), hc⟩ :=
    P.GT.toFamily.smul_generator_surjective d (P.pair d hA hB)
  have hc' : c • P.GT.generator d = P.pair d hA hB := hc
  have hcne : c ≠ 0 := fun h0 => hp (by simpa only [h0, zero_smul] using hc'.symm)
  have hfun : (fun msk : ZMod (P.G₀.order d) =>
      P.sokDeriveLeft (P.sokExtractLeft msk hA) hB) =
      (fun z => z • P.GT.generator d) ∘ Equiv.mulRight₀ c hcne := by
    funext msk
    simp only [Function.comp_apply, Equiv.mulRight₀_apply, sokDeriveLeft, sokExtractLeft,
      map_smul, LinearMap.smul_apply]
    rw [← hc', smul_smul]
  rw [hfun, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]

/-- **Key uniformity over a uniform peer share**: for `msk ≠ 0` and `hA ≠ 0`, deriving with a
uniform peer element `β • g₁` induces the uniform key distribution on `P.GT.Carrier d`. -/
theorem map_sokDeriveLeft_peer_uniform {d : P.G₀.Desc} {msk : ZMod (P.G₀.order d)}
    (hmsk : msk ≠ 0) {hA : P.G₀.Carrier d} (hA0 : hA ≠ 0) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        (fun β => P.sokDeriveLeft (P.sokExtractLeft msk hA) (β • P.G₁.generator d)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
        (fun z => z • P.GT.generator d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨α, hα⟩ := P.G₀.smul_generator_surjective d hA
  have hα0 : α ≠ 0 := fun h0 => hA0 (by simpa only [h0, zero_smul] using hα.symm)
  have hne : msk * α ≠ 0 := mul_ne_zero hmsk hα0
  have hfun : (fun β : ZMod (P.G₀.order d) =>
      P.sokDeriveLeft (P.sokExtractLeft msk hA) (β • P.G₁.generator d)) =
      (fun z => z • P.GT.generator d) ∘ Equiv.mulLeft₀ (msk * α) hne := by
    funext β
    simp only [Function.comp_apply, Equiv.mulLeft₀_apply, sokDeriveLeft, sokExtractLeft, ← hα,
      smul_smul, P.pair_smul_generator_smul_generator]
  rw [hfun, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]

/-! ### 2. `KeyExchange` integration and passive `DecisionBDH` reduction -/

/-- A passive transcript of an honest SOK-NIKE execution: group parameters `d`, KGC public pair
`(α • g₀, α • g₁)`, Alice's identity group share `hA ∈ G₀`, and Bob's identity group share
`hB ∈ G₁`. -/
structure SOKTranscript where
  /-- Public pairing group parameters. -/
  groupParameters : P.G₀.Desc
  /-- First-group master public key `α • g₀`. -/
  masterPubZero : P.G₀.Carrier groupParameters
  /-- Second-group master public key `α • g₁`. -/
  masterPubOne : P.G₁.Carrier groupParameters
  /-- Alice's hashed identity element `hA = β • g₀`. -/
  aliceShare : P.G₀.Carrier groupParameters
  /-- Bob's hashed identity element `hB = γ • g₁`. -/
  bobShare : P.G₁.Carrier groupParameters

/-- Encoding of an SOK transcript as group parameters and four encoded group elements. -/
enc_structure encSOKTranscript (P : PairingGroupFamily) : SOKTranscript P where
  groupParameters : P.G₀.encDesc,
  masterPubZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  masterPubOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  aliceShare : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  bobShare : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters)

/-- A derived SOK shared key lies in the target group `P.GT` named by the transcript. -/
abbrev SOKKey (transcript : P.SOKTranscript) : Type :=
  P.GT.Carrier transcript.groupParameters

/-- Encoding of an SOK shared key in `P.GT.Carrier transcript.groupParameters`. -/
@[expose] def encSOKKey (transcript : P.SOKTranscript) : P.SOKKey transcript ↪ List Bool :=
  ⟨P.GT.encode transcript.groupParameters, P.GT.encode_injective _⟩

/-- Unfold `encSOKKey` to `P.GT.encode`. -/
@[simp] theorem encSOKKey_apply (transcript : P.SOKTranscript) (key : P.SOKKey transcript) :
    P.encSOKKey transcript key = P.GT.encode transcript.groupParameters key :=
  rfl

variable {P} in
/-- A computed SOK shared key is encoded by the word of its target-group element. -/
@[fun_prop] theorem computableInPolyTime_encSOKKey {α : Type} {enc : α ↪ List Bool}
    {t : α → P.SOKTranscript} {key : (a : α) → P.SOKKey (t a)}
    (h : ComputableInPolyTime (fun a => P.GT.encode (t a).groupParameters (key a)) enc encBits) :
    ComputableInPolyTime (fun a => P.encSOKKey (t a) (key a)) enc encBits :=
  h

/-- The ideal-sampling SOK-NIKE execution in group `d` (`[BonehShoup2023]`, Exercise 15.20,
p. 679): draws `α, β, γ ← PMF.uniformOfFintype (ZMod q)` (master secret `α` and identity exponents
`β, γ`) and outputs both parties' non-interactively derived target-group keys. -/
@[expose] noncomputable def sokExecution (d : P.G₀.Desc) :
    PMF (KeyExchange.Outcome P.SOKTranscript P.SOKKey) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let mpk₀ := α • P.G₀.generator d
  let mpk₁ := α • P.G₁.generator d
  let hA := β • P.G₀.generator d
  let hB := γ • P.G₁.generator d
  return {
    transcript := ⟨d, mpk₀, mpk₁, hA, hB⟩
    aliceKey := P.sokDeriveLeft (P.sokExtractLeft α hA) hB
    bobKey := P.sokDeriveRight hA (P.sokExtractRight α hB) }

/-- The ideal-sampling SOK key-exchange protocol over setup distribution `setup`. -/
@[expose] noncomputable def sokKeyExchange (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.SOKTranscript P.SOKKey where
  execute n := (setup n).bind P.sokExecution

/-- Characterize every honest ideal SOK execution outcome in terms of `(α, β, γ)`. -/
theorem mem_support_sokExecution {d : P.G₀.Desc}
    {outcome : KeyExchange.Outcome P.SOKTranscript P.SOKKey}
    (h : outcome ∈ (P.sokExecution d).support) :
    ∃ α β γ : ZMod (P.G₀.order d), outcome = {
      transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β • P.G₀.generator d, γ • P.G₁.generator d⟩
      aliceKey := (α * β * γ) • P.GT.generator d
      bobKey := (α * β * γ) • P.GT.generator d } := by
  supp_cases h [sokExecution] with ⟨α, β, γ, rfl⟩
  refine ⟨α, β, γ, ?_⟩
  simp only [sokDeriveLeft, sokDeriveRight, sokExtractLeft, sokExtractRight, smul_smul,
    P.pair_smul_generator_smul_generator, mul_assoc, mul_left_comm β α γ]

/-- **Ideal SOK correctness**: Alice and Bob derive the same key `(α * β * γ) • gT`. -/
theorem sokKeyExchange_correct (setup : ℕ → PMF P.G₀.Desc) :
    (P.sokKeyExchange setup).Correct := by
  intro n outcome h
  supp_cases h [sokKeyExchange] with ⟨d, -, h⟩
  rcases P.mem_support_sokExecution h with ⟨_, _, _, rfl⟩
  rfl

/-- Ideal target-group key: a uniform element `δ • gT` of `P.GT` named by `transcript`. -/
@[expose] noncomputable def sokIdealKey (transcript : P.SOKTranscript) :
    PMF (P.SOKKey transcript) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order transcript.groupParameters))).map
    fun δ => δ • P.GT.generator transcript.groupParameters

/-- Reduce passive SOK eavesdropping to Decision BDH: reinterprets a DBDH challenge
`(u₀, u₁, v₀, w₁, z)` as the SOK view `⟨⟨d, u₀, u₁, v₀, w₁⟩, z⟩`. -/
@[expose] def sokEavToDBDH (adversary : Eavesdropper P.SOKTranscript P.SOKKey) :
    P.DBDHDistinguisher :=
  fun n d mpk₀ mpk₁ hA hB z => adversary n ⟨⟨d, mpk₀, mpk₁, hA, hB⟩, z⟩

/-- Fixed-group real eavesdropping view on `sokExecution` matches `dbdhRealExperiment`. -/
theorem withSetup_realView_sokExecution (adversary : Eavesdropper P.SOKTranscript P.SOKKey)
    (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (realView (P.sokExecution d)) (adversary n) =
      ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (P.sokEavToDBDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, realView, sokExecution, eval_dbdhRealExperiment,
    sokEavToDBDH, sokDeriveLeft, sokExtractLeft, smul_smul,
    P.pair_smul_generator_smul_generator]

/-- Fixed-group ideal eavesdropping view on `sokExecution` matches `dbdhRandomExperiment`. -/
theorem withSetup_idealView_sokExecution (adversary : Eavesdropper P.SOKTranscript P.SOKKey)
    (n : ℕ) (d : P.G₀.Desc) :
    Game.withSetup (idealView P.sokIdealKey (P.sokExecution d)) (adversary n) =
      ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (P.sokEavToDBDH adversary n d)) := by
  simp only [pmf_norm, Game.withSetup, idealView, sokExecution, sokIdealKey,
    eval_dbdhRandomExperiment, sokEavToDBDH]

/-- The real eavesdropping game on `sokKeyExchange` equals `P.dbdhRealGame`. -/
theorem realGame_sokKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    (P.sokKeyExchange setup).realGame adversary n =
      P.dbdhRealGame setup (P.sokEavToDBDH adversary) n := by
  rw [dbdhRealGame, Game.withSetup]
  simp only [KeyExchange.realGame, sokKeyExchange, KeyExchange.withSetup_realView_bind,
    withSetup_realView_sokExecution]

/-- The ideal eavesdropping game on `sokKeyExchange` equals `P.dbdhRandomGame`. -/
theorem idealGame_sokKeyExchange (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    (P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) adversary n =
      P.dbdhRandomGame setup (P.sokEavToDBDH adversary) n := by
  rw [dbdhRandomGame, Game.withSetup]
  simp only [KeyExchange.idealGame, sokKeyExchange, KeyExchange.withSetup_idealView_bind,
    withSetup_idealView_sokExecution]

open scoped KeyExchange in
/-- The DBDH reduction `sokEavToDBDH` preserves uniform strict PPT. -/
theorem isPPT_sokEavToDBDH {adversary : Eavesdropper P.SOKTranscript P.SOKKey}
    (hA : adversary.IsPPT P.encSOKTranscript P.encSOKKey) :
    (P.sokEavToDBDH adversary).IsPPT :=
  IsPPTOn.preprocess hA (prepare := fun x : P.DBDHInput =>
    (x.secParam, (⟨⟨x.groupParameters, x.leftZero, x.leftOne, x.rightZero, x.thirdOne⟩,
      x.candidateTarget⟩ : View P.SOKTranscript P.SOKKey)))
    (by fun_prop)

/-- Ideal-sampling step toward passive SOK-NIKE eavesdropper security under `DecisionBDH`. -/
theorem DecisionBDH.sokKeyExchange_eavSecure_ideal {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (P.sokKeyExchange setup).EavSecure P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro adversary hA
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange] using
    hDBDH _ (P.isPPT_sokEavToDBDH hA)

/-! ### 3. Fair-coin PPT execution and Decision-BDH passive security -/

/-- Fair-coin executable SOK-NIKE run at security parameter `n` and pairing group `d`: draws three
exponents with `P.G₀.sampleExp n d` (within `1 / 2 ^ n` statistical distance of uniform on
`ZMod q`), forms `(α • g₀, α • g₁, β • g₀, γ • g₁)`, and returns both parties' derived keys. -/
@[expose] noncomputable def sokExecutionProb (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (KeyExchange.Outcome P.SOKTranscript P.SOKKey) := do
  let a ← P.G₀.sampleExp n d
  let b ← P.G₀.sampleExp n d
  let c ← P.G₀.sampleExp n d
  let α : ZMod (P.G₀.order d) := a
  let β : ZMod (P.G₀.order d) := b
  let γ : ZMod (P.G₀.order d) := c
  let mpk₀ := α • P.G₀.generator d
  let mpk₁ := α • P.G₁.generator d
  let hA := β • P.G₀.generator d
  let hB := γ • P.G₁.generator d
  return {
    transcript := ⟨d, mpk₀, mpk₁, hA, hB⟩
    aliceKey := P.sokDeriveLeft (P.sokExtractLeft α hA) hB
    bobKey := P.sokDeriveRight hA (P.sokExtractRight α hB) }

/-- The fair-coin executable SOK-NIKE protocol over setup law `setup`. -/
@[expose] noncomputable def sokKeyExchangeProb (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange P.SOKTranscript P.SOKKey where
  execute n := (setup n).bind fun d => ProbComp.eval (P.sokExecutionProb n d)

open scoped KeyExchange PairingGroupFamily PrimeOrderGroupFamily in
/-- Honest fair-coin execution `sokExecutionProb` is uniform strict PPT whenever `n` and `d` are
computable in polynomial time. -/
theorem isPPTOn_sokExecutionProb {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (KeyExchange.encOutcome P.encSOKTranscript P.encSOKKey)
      (fun a => P.sokExecutionProb (n a) (d a)) := by
  refine (P.G₀.isPPTOn_sampleExp hn hd).bind_with ?_
  refine (P.G₀.isPPTOn_sampleExp
    (n := fun p : γ × ℕ => n p.fst) (d := fun p : γ × ℕ => d p.fst)
    (hn.comp (ComputableInPolyTime.fst encIn encNat))
    (hd.comp (ComputableInPolyTime.fst encIn encNat))).bind_with ?_
  refine (P.G₀.isPPTOn_sampleExp
    (n := fun p : (γ × ℕ) × ℕ => n p.fst.fst) (d := fun p : (γ × ℕ) × ℕ => d p.fst.fst)
    (hn.comp ((ComputableInPolyTime.fst encIn encNat).comp (ComputableInPolyTime.fst _ encNat)))
    (hd.comp ((ComputableInPolyTime.fst encIn encNat).comp
      (ComputableInPolyTime.fst _ encNat)))).bind_with ?_
  exact ComputableInPolyTime.isPPTOn (by fun_prop)

/-- **Fair-coin SOK correctness**: Alice and Bob output equal shared keys on every execution. -/
theorem sokKeyExchangeProb_correct (setup : ℕ → PMF P.G₀.Desc) :
    (P.sokKeyExchangeProb setup).Correct := by
  intro n outcome h
  supp_cases h [sokKeyExchangeProb, sokExecutionProb] with ⟨d, -, a, -, b, -, c, -, rfl⟩
  exact P.sokDeriveLeft_eq_sokDeriveRight _ _ _

/-- Replacing `sokKeyExchangeProb` by `sokKeyExchange` before any Boolean continuation changes
`Game.advantage` by at most `3 / 2 ^ n`. -/
theorem advantage_bind_sokKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (k : KeyExchange.Outcome P.SOKTranscript P.SOKKey → Game) :
    Game.advantage
        (((P.sokKeyExchangeProb setup).execute n).bind k)
        (((P.sokKeyExchange setup).execute n).bind k) ≤
      3 / 2 ^ n := by
  simp only [sokKeyExchangeProb, sokKeyExchange, PMF.bind_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simpa only [sokExecutionProb, sokExecution, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
    P.G₀.advantage_bind_sampleExp_triple_le n d fun α β γ => k
      { transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
          β • P.G₀.generator d, γ • P.G₁.generator d⟩
        aliceKey := P.sokDeriveLeft (P.sokExtractLeft α (β • P.G₀.generator d))
          (γ • P.G₁.generator d)
        bobKey := P.sokDeriveRight (β • P.G₀.generator d)
          (P.sokExtractRight α (γ • P.G₁.generator d)) }

/-- **Concrete passive SOK security reduction**: any eavesdropper's advantage against
`sokKeyExchangeProb` is bounded by the Decision-BDH advantage of `sokEavToDBDH` plus `6 / 2 ^ n`.
-/
theorem advantage_eavGame_sokKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper P.SOKTranscript P.SOKKey) (n : ℕ) :
    Game.advantage
        ((P.sokKeyExchangeProb setup).realGame adversary n)
        ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) adversary n) ≤
      Game.advantage
          (P.dbdhRealGame setup (P.sokEavToDBDH adversary) n)
          (P.dbdhRandomGame setup (P.sokEavToDBDH adversary) n) +
        6 / 2 ^ n := by
  have hreal : Game.advantage ((P.sokKeyExchangeProb setup).realGame adversary n)
      ((P.sokKeyExchange setup).realGame adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => ProbComp.eval (adversary n ⟨outcome.transcript, outcome.aliceKey⟩))
  have hideal : Game.advantage
      ((P.sokKeyExchangeProb setup).idealGame (fun _ => P.sokIdealKey) adversary n)
      ((P.sokKeyExchange setup).idealGame (fun _ => P.sokIdealKey) adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      P.advantage_bind_sokKeyExchangeProb_le setup n
        (fun outcome => (P.sokIdealKey outcome.transcript).bind
          fun key => ProbComp.eval (adversary n ⟨outcome.transcript, key⟩))
  have h4 := Game.advantage_four_hop_le hreal hideal
  rw [P.realGame_sokKeyExchange, P.idealGame_sokKeyExchange] at h4
  refine h4.trans_eq (NNReal.eq ?_)
  push_cast; ring

/-- **Passive SOK-NIKE security under `DecisionBDH`**: if `P.DecisionBDH setup` holds, then the
fair-coin SOK protocol `P.sokKeyExchangeProb setup` satisfies `KeyExchange.EavSecure` against
uniform strict PPT eavesdroppers with target-group ideal key `P.sokIdealKey`. -/
theorem DecisionBDH.sokKeyExchangeProb_eavSecure {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (P.sokKeyExchangeProb setup).EavSecure P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  intro adversary hA
  have hideal := hDBDH.sokKeyExchange_eavSecure_ideal adversary hA
  simp only [P.realGame_sokKeyExchange, P.idealGame_sokKeyExchange] at hideal
  negligible using P.advantage_eavGame_sokKeyExchangeProb_le setup adversary

end Cslib.Crypto.PairingGroupFamily
