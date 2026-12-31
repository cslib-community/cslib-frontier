/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Real
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Plain-Model Unauthenticated-Network Impossibility for `fauth` and `fsmt`

This module proves original concrete quantitative MITM trade-offs and statistical call-bounded UC
impossibility theorems at `C = empty` (both sender `0` and receiver `1` honest) for any plain-model
unauthenticated-network protocol `PlainChannelProtocol` (`Defs.lean`) targeting `fauth dom` or
`fsmt dom` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`).

## Attacks and quantitative trade-offs

1. **Active sender impersonation (`forgeEnv`):** never activates party `0`, simulating sender `0`
   locally against honest receiver `1` over `step1To0`/`deliverTo1`. Real probability equals
   `P.acceptProb` (matching `honestEnv`). Ideal probability against `fauth dom` or `fsmt dom` is
   identically `0` (`PMF.pure false`) for every simulator `S` (even unbounded), yielding exact
   advantage `P.acceptProb` and refuting `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes`.
2. **Active two-session MITM message substitution (`mitmSubstEnv`):** activates honest sender `0`
   on `m0` (paired with a local receiver `1'`) and runs a local sender `0'` on `m1 != m0` against
   honest receiver `1`. Real probability is `P.acceptProb m0 * P.acceptProb m1`; ideal probability
   against `fauth dom` or `fsmt dom` is identically `0`, yielding exact advantage
   `P.acceptProb m0 * P.acceptProb m1`.
3. **Active MITM confidentiality extraction (`extractSmtEnv`, `fsmt` only):** samples a uniform
   bit `b`, sends `m0` or `m1` (both admitted by `dom`) to honest sender `0`, interacts with `0`
   using a local receiver `1'` without activating party `1`, and tests `out1' = some m0`. Because
   `SmtStatus` reveals no message contents, the ideal distribution is identically
   `(ProbComp.uniform Bool).eval` (`succProbability = 1/2`) for every unbounded simulator `S`,
   yielding exact real advantage `|acceptProb m0 - recvProb m1 m0| / 2` and the trade-off
   `acceptProb m0 + acceptProb m1 <= 1 + 2 * adv`.

## Contrast with hybrid/setup realizations

With authenticated channels and key exchange (`padHybridProtocol` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Security.lean`), `fsmt` is
realized information-theoretically. Without setup over an unauthenticated network, even a
multi-round random-mask handshake protocol cannot prevent impersonation, message substitution, or
confidentiality extraction.

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries, and `TypedPush` counts only external queries.
- Simulators receive the static corruption set `C = empty` and are fixed before the environment.
- `PlainChannelProtocol.toProtocolOf` never overwrites honest party local I/O outputs.
- Closed non-vacuous `private example` witnesses instantiate `plainForwardChannelProtocol`
  (`acceptProb = 1`), `halfChannelProtocol` (`0 < acceptProb = 1/2 < 1`, `extractSmtEnv`
  advantage `1/4`), a rejecting protocol (`acceptProb = 0`), and a two-phase random-mask handshake
  protocol (`acceptProb = 1`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.plainForwardChannelProtocol`,
  `halfChannelProtocol`: concrete witness protocols (`acceptProb = 1` and `1/2`).

## Main results

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.advantage_forgeEnv_fauth_eq_acceptProb`,
  `advantage_forgeEnv_fsmt_eq_acceptProb`,
  `advantage_mitmSubstEnv_fauth_eq_mul`,
  `advantage_mitmSubstEnv_fsmt_eq_mul`,
  `coe_advantage_extractSmtEnv_fsmt_eq`,
  `acceptProb_add_le_of_extractSmtEnv`: exact advantage identities and quantitative trade-offs.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.not_emulatesDummyWithin_fauth`,
  `not_realizesWithin_fauth`, `not_realizes_fauth`,
  `not_emulatesDummyWithin_fsmt`, `not_realizesWithin_fsmt`, `not_realizes_fsmt`,
  `not_emulatesDummyWithin_fauth_of_subst`, `not_emulatesDummyWithin_fsmt_of_subst`,
  `not_emulatesDummyWithin_fsmt_of_extract`, `not_realizes_fsmt_of_extract`: concrete and
  asymptotic statistical UC impossibility theorems.
* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.plainForwardChannelProtocol_acceptProb`,
  `halfChannelProtocol_acceptProb`, `halfChannelProtocol_recvProb_ne`: exact witness probabilities.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: authenticated and secure message
  transmission over unauthenticated networks.
-/

namespace Cslib.Crypto.Protocols.UC.ChannelImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative advantage identities and UC impossibility -/

/-- Exact impersonation advantage against `fauth dom` at `C = empty` equals `P.acceptProb`. -/
public theorem advantage_forgeEnv_fauth_eq_acceptProb {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toAuthProtocol (fauth dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (forgeEnv AuthInput.recv P preSched postSched msg) κ z =
      P.acceptProb κ (preSched κ) (postSched κ) (msg κ) := by
  rw [advantage, PlainChannelProtocol.toAuthProtocol,
    eval_exec_real_forgeEnv authInputToOp AuthInput.recv rfl,
    eval_exec_fauth_forgeEnv_eq_pure_false, Game.advantage_pure_false,
    PlainChannelProtocol.acceptProb]

/-- Exact impersonation advantage against `fsmt dom` at `C = empty` equals `P.acceptProb`. -/
public theorem advantage_forgeEnv_fsmt_eq_acceptProb {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toSmtProtocol (fsmt dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (forgeEnv SmtInput.recv P preSched postSched msg) κ z =
      P.acceptProb κ (preSched κ) (postSched κ) (msg κ) := by
  rw [advantage, PlainChannelProtocol.toSmtProtocol,
    eval_exec_real_forgeEnv smtInputToOp SmtInput.recv rfl,
    eval_exec_fsmt_forgeEnv_eq_pure_false, Game.advantage_pure_false,
    PlainChannelProtocol.acceptProb]

/-- Exact two-session MITM substitution advantage against `fauth dom` at `C = empty`. -/
public theorem advantage_mitmSubstEnv_fauth_eq_mul {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ) :
    advantage P.toAuthProtocol (fauth dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1) κ z =
      P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
        P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ) := by
  rw [advantage, eval_exec_fauth_mitmSubstEnv_eq_pure_false dom P pre0 post0 pre1 post1 m0 m1 S κ z
      hne, Game.advantage_pure_false, PlainChannelProtocol.toAuthProtocol,
    eval_exec_real_mitmSubstEnv authInputToOp AuthInput.send AuthInput.recv (fun _ => rfl) rfl]

/-- Exact two-session MITM substitution advantage against `fsmt dom` at `C = empty`. -/
public theorem advantage_mitmSubstEnv_fsmt_eq_mul {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ) :
    advantage P.toSmtProtocol (fsmt dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1) κ z =
      P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
        P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ) := by
  rw [advantage, eval_exec_fsmt_mitmSubstEnv_eq_pure_false dom P pre0 post0 pre1 post1 m0 m1 S κ z
      hne, Game.advantage_pure_false, PlainChannelProtocol.toSmtProtocol,
    eval_exec_real_mitmSubstEnv smtInputToOp SmtInput.send SmtInput.recv (fun _ => rfl) rfl]

/-- Exact confidentiality-extraction advantage against `fsmt dom` at `C = empty` when both
`m0 kappa` and `m1 kappa` lie in `dom kappa`. -/
public theorem coe_advantage_extractSmtEnv_fsmt_eq {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (h0 : dom κ (m0 κ) = true) (h1 : dom κ (m1 κ) = true) :
    (advantage P.toSmtProtocol (fsmt dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (extractSmtEnv P preSched postSched m0 m1) κ z : ℝ) =
      |(P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) -
        (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ)| / 2 := by
  have hle1 : P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) ≤ 1 := by
    rw [PlainChannelProtocol.recvProb]
    exact (ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq
      ENNReal.toNNReal_one
  rw [advantage, eval_exec_fsmt_extractSmtEnv_eq_uniform dom P preSched postSched m0 m1 S κ z h0 h1,
    ProbComp.eval_uniform, ← Game.guessingAdvantage, Game.coe_guessingAdvantage,
    succProbability_exec_real_extractSmtEnv]
  push_cast [NNReal.coe_sub hle1]
  rw [show ((P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) +
      (1 - (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ))) / 2 - 1 / 2 =
      ((P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) -
        (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ)) / 2 by ring]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Quantitative confidentiality trade-off against `fsmt dom`: for distinct admitted messages
`m0 kappa != m1 kappa`, `acceptProb m0 + acceptProb m1 <= 1 + 2 * adv(extractSmtEnv)`. -/
public theorem acceptProb_add_le_of_extractSmtEnv {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : m0 κ ≠ m1 κ)
    (h0 : dom κ (m0 κ) = true) (h1 : dom κ (m1 κ) = true) :
    P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        P.acceptProb κ (preSched κ) (postSched κ) (m1 κ) ≤
      1 + 2 * advantage P.toSmtProtocol (fsmt dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (extractSmtEnv P preSched postSched m0 m1) κ z := by
  have hdisj : (P.acceptProb κ (preSched κ) (postSched κ) (m1 κ) : ℝ) +
      (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ) ≤ 1 := by
    exact_mod_cast acceptProb_add_recvProb_le_one P κ (preSched κ) (postSched κ) hne.symm
  have hadv := coe_advantage_extractSmtEnv_fsmt_eq dom P preSched postSched m0 m1 S κ z h0 h1
  have hsub := le_abs_self ((P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) -
    (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ))
  have hreal : (P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) +
      (P.acceptProb κ (preSched κ) (postSched κ) (m1 κ) : ℝ) ≤
      1 + 2 * (advantage P.toSmtProtocol (fsmt dom).toProtocol (dummyAdversary 2 _ _) S ∅
        (extractSmtEnv P preSched postSched m0 m1) κ z : ℝ) := by linarith
  exact_mod_cast hreal

/-- Concrete statistical impossibility against the dummy adversary for `fauth dom`. -/
public theorem not_emulatesDummyWithin_fauth {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (preSched κ').length + (postSched κ').length + 1 ≤ pB.eval κ')
    (hgap : err (p0 + pB * (pStep + 1)) κ < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ EmulatesDummyWithin P.toAuthProtocol (fauth dom).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (forgeEnv AuthInput.recv P preSched postSched msg) (p0 + pB * (pStep + 1))
    (fun κ' z' => (isQueryBounded_forgeEnv AuthInput.recv P preSched postSched msg κ' z'
      (h0 κ') (hIn0 κ') (hS0 κ') (hR0 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_forgeEnv_fauth_eq_acceptProb] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `fauth dom`. -/
public theorem not_realizesWithin_fauth {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (preSched κ').length + (postSched κ').length + 1 ≤ pB.eval κ')
    (hgap : err 1 (p0 + pB * (pStep + 1)) κ < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ RealizesWithin P.toAuthProtocol (fauth dom) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fauth dom P preSched postSched msg p0 pStep pB pD (err 1) κ
      h0 hIn0 hS0 hR0 hpB hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `fauth dom`. -/
public theorem not_realizes_fauth {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Realizes P.toAuthProtocol (fauth dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (p0 + pB * (pStep + 1))
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, h2⟩ := (hacc.and hsmall).exists
  have hle := hadv ∅ (forgeEnv AuthInput.recv P preSched postSched msg) (fun κ' z' =>
    (isQueryBounded_forgeEnv AuthInput.recv P preSched postSched msg κ' z'
      (h0 κ') (hIn0 κ') (hS0 κ') (hR0 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_forgeEnv_fauth_eq_acceptProb] at hle
  exact not_lt_of_ge (h1.trans hle) h2

/-- Concrete statistical impossibility against the dummy adversary for `fsmt dom`. -/
public theorem not_emulatesDummyWithin_fsmt {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (preSched κ').length + (postSched κ').length + 1 ≤ pB.eval κ')
    (hgap : err (p0 + pB * (pStep + 1)) κ < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ EmulatesDummyWithin P.toSmtProtocol (fsmt dom).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (forgeEnv SmtInput.recv P preSched postSched msg) (p0 + pB * (pStep + 1))
    (fun κ' z' => (isQueryBounded_forgeEnv SmtInput.recv P preSched postSched msg κ' z'
      (h0 κ') (hIn0 κ') (hS0 κ') (hR0 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_forgeEnv_fsmt_eq_acceptProb] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `fsmt dom`. -/
public theorem not_realizesWithin_fsmt {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (preSched κ').length + (postSched κ').length + 1 ≤ pB.eval κ')
    (hgap : err 1 (p0 + pB * (pStep + 1)) κ < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ RealizesWithin P.toSmtProtocol (fsmt dom) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fsmt dom P preSched postSched msg p0 pStep pB pD (err 1) κ
      h0 hIn0 hS0 hR0 hpB hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `fsmt dom`. -/
public theorem not_realizes_fsmt {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Realizes P.toSmtProtocol (fsmt dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (p0 + pB * (pStep + 1))
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, h2⟩ := (hacc.and hsmall).exists
  have hle := hadv ∅ (forgeEnv SmtInput.recv P preSched postSched msg) (fun κ' z' =>
    (isQueryBounded_forgeEnv SmtInput.recv P preSched postSched msg κ' z'
      (h0 κ') (hIn0 κ') (hS0 κ') (hR0 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_forgeEnv_fsmt_eq_acceptProb] at hle
  exact not_lt_of_ge (h1.trans hle) h2

/-- Concrete MITM message-substitution refutation against `fauth dom`. -/
public theorem not_emulatesDummyWithin_fauth_of_subst {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (p0 p1 pStep pB pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (h1 : ∀ κ', (P.init1 κ').IsQueryBounded (p1.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hIn1 : ∀ κ' x s, (P.onInput1 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hS1 : ∀ κ' s, (P.send1 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR1 : ∀ κ' m s, (P.recv1 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (pre0 κ').length + (post0 κ').length + (pre1 κ').length + (post1 κ').length + 2
      ≤ pB.eval κ')
    (hne : m0 κ ≠ m1 κ)
    (hgap : err (p0 + p1 + pB * (pStep + 1)) κ <
      P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
        P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ)) :
    ¬ EmulatesDummyWithin P.toAuthProtocol (fauth dom).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1)
    (p0 + p1 + pB * (pStep + 1))
    (fun κ' z' => (isQueryBounded_mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1
      post1 m0 m1 κ' z' (h0 κ') (h1 κ') (hIn0 κ') (hIn1 κ') (hS0 κ') (hR0 κ') (hS1 κ')
      (hR1 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_mitmSubstEnv_fauth_eq_mul dom P pre0 post0 pre1 post1 m0 m1 S κ [] hne] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete MITM message-substitution refutation against `fsmt dom`. -/
public theorem not_emulatesDummyWithin_fsmt_of_subst {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (p0 p1 pStep pB pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h0 : ∀ κ', (P.init0 κ').IsQueryBounded (p0.eval κ'))
    (h1 : ∀ κ', (P.init1 κ').IsQueryBounded (p1.eval κ'))
    (hIn0 : ∀ κ' x s, (P.onInput0 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hIn1 : ∀ κ' x s, (P.onInput1 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS0 : ∀ κ' s, (P.send0 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR0 : ∀ κ' m s, (P.recv0 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hS1 : ∀ κ' s, (P.send1 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR1 : ∀ κ' m s, (P.recv1 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (pre0 κ').length + (post0 κ').length + (pre1 κ').length + (post1 κ').length + 2
      ≤ pB.eval κ')
    (hne : m0 κ ≠ m1 κ)
    (hgap : err (p0 + p1 + pB * (pStep + 1)) κ <
      P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
        P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ)) :
    ¬ EmulatesDummyWithin P.toSmtProtocol (fsmt dom).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1)
    (p0 + p1 + pB * (pStep + 1))
    (fun κ' z' => (isQueryBounded_mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1
      post1 m0 m1 κ' z' (h0 κ') (h1 κ') (hIn0 κ') (hIn1 κ') (hS0 κ') (hR0 κ') (hS1 κ')
      (hR1 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_mitmSubstEnv_fsmt_eq_mul dom P pre0 post0 pre1 post1 m0 m1 S κ [] hne] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete MITM confidentiality-extraction refutation against `fsmt dom`. -/
public theorem not_emulatesDummyWithin_fsmt_of_extract {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (p1 pStep pB pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (h1 : ∀ κ', (P.init1 κ').IsQueryBounded (p1.eval κ'))
    (hIn1 : ∀ κ' x s, (P.onInput1 κ' x s).IsQueryBounded (pStep.eval κ'))
    (hS1 : ∀ κ' s, (P.send1 κ' s).IsQueryBounded (pStep.eval κ'))
    (hR1 : ∀ κ' m s, (P.recv1 κ' m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (preSched κ').length + (postSched κ').length + 1 ≤ pB.eval κ')
    (hne : m0 κ ≠ m1 κ) (hd0 : dom κ (m0 κ) = true) (hd1 : dom κ (m1 κ) = true)
    (hgap : 1 + 2 * err (1 + p1 + pB * (pStep + 1)) κ <
      P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        P.acceptProb κ (preSched κ) (postSched κ) (m1 κ)) :
    ¬ EmulatesDummyWithin P.toSmtProtocol (fsmt dom).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (extractSmtEnv P preSched postSched m0 m1) (1 + p1 + pB * (pStep + 1))
    (fun κ' z' => (isQueryBounded_extractSmtEnv P preSched postSched m0 m1 κ' z'
      (h1 κ') (hIn1 κ') (hS1 κ') (hR1 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  have htr := acceptProb_add_le_of_extractSmtEnv dom P preSched postSched m0 m1 S κ [] hne hd0 hd1
  exact not_lt_of_ge
    (htr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle zero_le))) hgap

/-- Asymptotic MITM confidentiality-extraction impossibility against `fsmt dom`. -/
public theorem not_realizes_fsmt_of_extract {S0 S1 Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (p1 pStep pB : Polynomial ℕ)
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    (hne : ∀ᶠ κ in Filter.atTop, m0 κ ≠ m1 κ)
    (hd0 : ∀ᶠ κ in Filter.atTop, dom κ (m0 κ) = true)
    (hd1 : ∀ᶠ κ in Filter.atTop, dom κ (m1 κ) = true)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop,
      1 + 2 * c ≤ P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        P.acceptProb κ (preSched κ) (postSched κ) (m1 κ)) :
    ¬ Realizes P.toSmtProtocol (fsmt dom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (1 + p1 + pB * (pStep + 1))
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, hneκ, hd0κ, hd1κ, haccκ, hltκ⟩ :=
    (hne.and (hd0.and (hd1.and (hacc.and hsmall)))).exists
  have hle := hadv ∅ (extractSmtEnv P preSched postSched m0 m1) (fun κ' z' =>
    (isQueryBounded_extractSmtEnv P preSched postSched m0 m1 κ' z'
      (h1 κ') (hIn1 κ') (hS1 κ') (hR1 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  have htr := acceptProb_add_le_of_extractSmtEnv dom P preSched postSched m0 m1 S κ []
    hneκ hd0κ hd1κ
  have h2lt : 1 + 2 * ν κ < 1 + 2 * c :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hltκ (by norm_num : (0 : ℝ≥0) < 2))
  exact not_lt_of_ge
    (haccκ.trans (htr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle zero_le)))) h2lt

/-! ### Concrete witness protocols and closed non-vacuous examples -/

/-- Simple forwarding plain-model channel protocol (`acceptProb = 1` along `([], [.toRecv])`). -/
@[expose] public def plainForwardChannelProtocol :
    PlainChannelProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | some m => pure (none, some m)
    | none => pure (none, s)
  onInput1 _ x s :=
    match x with
    | none => pure (s, none)
    | some _ => pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

/-- Half-accepting plain-model channel protocol (`acceptProb = 1/2` along `([], [.toRecv])`). -/
@[expose] public noncomputable def halfChannelProtocol :
    PlainChannelProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | some m => pure (none, some m)
    | none => pure (none, s)
  onInput1 _ x s :=
    match x with
    | none => pure (s, none)
    | some _ => pure (none, s)
  send0 _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

/-- Exact delivery probability `1` for `plainForwardChannelProtocol`. -/
public theorem plainForwardChannelProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    plainForwardChannelProtocol.acceptProb κ [] [.toRecv] m = 1 := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.acceptOutGame]
  have h : (ProbComp.eval do
      let s0 ← plainForwardChannelProtocol.init0 κ
      let s1 ← plainForwardChannelProtocol.init1 κ
      let (s0, s1) ← runDirectSched plainForwardChannelProtocol κ [] s0 s1
      let (_, s0) ← plainForwardChannelProtocol.onInput0 κ (some m) s0
      let (_, s1) ← runDirectSched plainForwardChannelProtocol κ [.toRecv] s0 s1
      let (out, _) ← plainForwardChannelProtocol.onInput1 κ none s1
      pure out) = PMF.pure (some m) := by
    simp [plainForwardChannelProtocol, runDirectSched]
  rw [h, PMF.pure_map]
  simpa using Game.succProbability_pure_true

/-- Exact delivery probability `1/2` for `halfChannelProtocol`. -/
public theorem halfChannelProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    halfChannelProtocol.acceptProb κ [] [.toRecv] m = (1 / 2 : ℝ≥0) := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.acceptOutGame]
  have h : ((ProbComp.eval do
      let s0 ← halfChannelProtocol.init0 κ
      let s1 ← halfChannelProtocol.init1 κ
      let (s0, s1) ← runDirectSched halfChannelProtocol κ [] s0 s1
      let (_, s0) ← halfChannelProtocol.onInput0 κ (some m) s0
      let (_, s1) ← runDirectSched halfChannelProtocol κ [.toRecv] s0 s1
      let (out, _) ← halfChannelProtocol.onInput1 κ none s1
      pure out).map fun out => decide (out = some m)) = (ProbComp.uniform Bool).eval := by
    simp only [halfChannelProtocol, runDirectSched, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp
  rw [h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

/-- Off-diagonal output probability `0` for `halfChannelProtocol` on distinct messages. -/
public theorem halfChannelProtocol_recvProb_ne (κ : ℕ) {m target : List Bool} (hne : m ≠ target) :
    halfChannelProtocol.recvProb κ [] [.toRecv] m target = 0 := by
  rw [PlainChannelProtocol.recvProb, PlainChannelProtocol.acceptOutGame]
  have h : (ProbComp.eval do
      let s0 ← halfChannelProtocol.init0 κ
      let s1 ← halfChannelProtocol.init1 κ
      let (s0, s1) ← runDirectSched halfChannelProtocol κ [] s0 s1
      let (_, s0) ← halfChannelProtocol.onInput0 κ (some m) s0
      let (_, s1) ← runDirectSched halfChannelProtocol κ [.toRecv] s0 s1
      let (out, _) ← halfChannelProtocol.onInput1 κ none s1
      pure out) (some target) = 0 := by
    simp only [halfChannelProtocol, runDirectSched, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, tsum_bool,
      PMF.pure_apply]
    simp [hne.symm]
  rw [h, ENNReal.toNNReal_zero]

private def rejectChannelProtocol :
    PlainChannelProtocol (Option (List Bool)) Unit (List Bool) where
  init0 _ := pure none
  init1 _ := pure ()
  onInput0 _ x s :=
    match x with
    | some m => pure (none, some m)
    | none => pure (none, s)
  onInput1 _ _ s := pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private noncomputable def handshakeChannelProtocol :
    PlainChannelProtocol (Option Bool × Option (List Bool))
      (Option Bool × Option (List Bool)) (Bool × Bool × List Bool) where
  init0 _ := pure (none, none)
  init1 _ := pure (none, none)
  onInput0 _ x s :=
    match x with
    | some m => pure (none, (s.1, some m))
    | none => pure (none, s)
  onInput1 _ x s :=
    match x with
    | none => pure (s.2, (s.1, none))
    | some _ => pure (none, s)
  send0 _ s :=
    match s.1, s.2 with
    | none, _ => do
      let k ← ProbComp.uniform Bool
      pure (some (false, k, []), (some k, s.2))
    | some k, some m => pure (some (true, false, m.map (xor k)), (some k, none))
    | some _, none => pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s :=
    match s.1 with
    | some k => pure (some (false, k, []), s)
    | none => pure (none, s)
  recv1 _ msg s :=
    match msg.1 with
    | false => pure (some msg.2.1, s.2)
    | true => pure (s.1, some (msg.2.2.map (xor (s.1.getD false))))

-- Closed asymptotic impossibility witnesses against `fauth` and `fsmt`.
private example :
    ¬ Realizes plainForwardChannelProtocol.toAuthProtocol (fauth fun κ w => w.length == κ) ∧
      ¬ Realizes plainForwardChannelProtocol.toSmtProtocol (fsmt fun κ w => w.length == κ) :=
  ⟨not_realizes_fauth _ plainForwardChannelProtocol (fun _ => []) (fun _ => [.toRecv])
      (fun κ => List.replicate κ false) 0 0 2
      (fun _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ x s => by
        rw [Polynomial.eval_zero]
        cases x <;> exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ => by simp) (c := 1) one_pos
      (Filter.Eventually.of_forall fun κ => by rw [plainForwardChannelProtocol_acceptProb]),
   not_realizes_fsmt _ plainForwardChannelProtocol (fun _ => []) (fun _ => [.toRecv])
      (fun κ => List.replicate κ false) 0 0 2
      (fun _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ x s => by
        rw [Polynomial.eval_zero]
        cases x <;> exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ => by simp) (c := 1) one_pos
      (Filter.Eventually.of_forall fun κ => by rw [plainForwardChannelProtocol_acceptProb])⟩

-- Closed fractional witness (`0 < 1/2 < 1`, impersonation refutation at `1/4`, and exact
-- `extractSmtEnv` advantage `1/4` on distinct admitted 1-bit messages).
private example (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
    (RoutedNetQ 2 SmtInput (PlainChannelNetQ (List Bool)))
    (RoutedNetR (List Bool) (Option (List Bool)))) :
    0 < halfChannelProtocol.acceptProb 1 [] [.toRecv] [false] ∧
      halfChannelProtocol.acceptProb 1 [] [.toRecv] [false] < 1 ∧
      ¬ EmulatesDummyWithin halfChannelProtocol.toAuthProtocol
          (fauth fun κ w => w.length == κ).toProtocol 0 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      advantage halfChannelProtocol.toSmtProtocol (fsmt fun κ w => w.length == κ).toProtocol
          (dummyAdversary 2 _ _) S ∅
          (extractSmtEnv halfChannelProtocol (fun _ => []) (fun _ => [.toRecv])
            (fun _ => [false]) (fun _ => [true])) 1 [] = (1 / 4 : ℝ≥0) := by
  refine ⟨by
      rw [halfChannelProtocol_acceptProb]
      norm_num,
    by
      rw [halfChannelProtocol_acceptProb]
      norm_num, ?_, ?_⟩
  · exact not_emulatesDummyWithin_fauth _ halfChannelProtocol (fun _ => []) (fun _ => [.toRecv])
      (fun κ => List.replicate κ false) 0 1 2 0 (fun _ _ => (1 / 4 : ℝ≥0)) 1
      (fun _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ x s => by
        simp only [Polynomial.eval_one]
        cases x <;> exact OracleComp.IsCostBounded.pure _ 1)
      (fun _ _ => by
        simp only [Polynomial.eval_one]
        exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ _ => by
        rw [Polynomial.eval_one]
        exact OracleComp.IsCostBounded.pure _ 1)
      (fun _ => by simp)
      (by
        rw [halfChannelProtocol_acceptProb]
        norm_num)
  · apply NNReal.eq
    rw [coe_advantage_extractSmtEnv_fsmt_eq _ _ _ _ _ _ S 1 [] (by decide) (by decide),
      halfChannelProtocol_acceptProb, halfChannelProtocol_recvProb_ne 1 (by decide)]
    norm_num

-- Closed zero-baseline witness (`acceptProb = 0`).
private example :
    rejectChannelProtocol.acceptProb 0 [] [.toRecv] [] = 0 := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.acceptOutGame]
  have h : ((ProbComp.eval do
      let s0 ← rejectChannelProtocol.init0 0
      let s1 ← rejectChannelProtocol.init1 0
      let (s0, s1) ← runDirectSched rejectChannelProtocol 0 [] s0 s1
      let (_, s0) ← rejectChannelProtocol.onInput0 0 (some []) s0
      let (_, s1) ← runDirectSched rejectChannelProtocol 0 [.toRecv] s0 s1
      let (out, _) ← rejectChannelProtocol.onInput1 0 none s1
      pure out).map fun out => decide (out = some [])) = PMF.pure false := by
    simp [rejectChannelProtocol, runDirectSched]
  rw [h]
  exact Game.succProbability_pure_false

-- Closed multi-phase random-mask handshake witness (`preSched = [.toRecv, .toSender]`,
-- `postSched = [.toRecv]`), refuted against `fsmt` by `extractSmtEnv` too.
private example :
    ¬ Realizes handshakeChannelProtocol.toSmtProtocol (fsmt fun κ w => w.length == κ + 1) :=
  not_realizes_fsmt_of_extract _ handshakeChannelProtocol
    (fun _ => [.toRecv, .toSender]) (fun _ => [.toRecv])
    (fun κ => false :: List.replicate κ false) (fun κ => true :: List.replicate κ false) 0 1 4
    (fun _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ x s => by
      simp only [Polynomial.eval_one]
      cases x <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ s => by
      rw [Polynomial.eval_one]
      dsimp only [handshakeChannelProtocol]
      cases s.1 <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ msg s => by
      rw [Polynomial.eval_one]
      dsimp only [handshakeChannelProtocol]
      cases msg.1 <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ => by simp)
    (Filter.Eventually.of_forall fun _ h => Bool.false_ne_true (List.cons.inj h).1)
    (Filter.Eventually.of_forall fun κ => by simp)
    (Filter.Eventually.of_forall fun κ => by simp)
    (c := 1 / 2) (by norm_num)
    (Filter.Eventually.of_forall fun κ => by
      have hacc (m : List Bool) :
          handshakeChannelProtocol.acceptProb κ [.toRecv, .toSender] [.toRecv] m = 1 := by
        rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
          PlainChannelProtocol.acceptOutGame]
        have h : ((ProbComp.eval do
            let s0 ← handshakeChannelProtocol.init0 κ
            let s1 ← handshakeChannelProtocol.init1 κ
            let (s0, s1) ← runDirectSched handshakeChannelProtocol κ [.toRecv, .toSender] s0 s1
            let (_, s0) ← handshakeChannelProtocol.onInput0 κ (some m) s0
            let (_, s1) ← runDirectSched handshakeChannelProtocol κ [.toRecv] s0 s1
            let (out, _) ← handshakeChannelProtocol.onInput1 κ none s1
            pure out).map fun out => decide (out = some m)) = PMF.pure true := by
          simp only [handshakeChannelProtocol, runDirectSched, pure_bind, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
          refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
          have hinv : ∀ x, k.xor (k.xor x) = x := fun x => by cases k <;> cases x <;> rfl
          simp [Function.comp_def, hinv]
        rw [h, Game.succProbability_pure_true]
      rw [hacc, hacc]
      norm_num)

end Cslib.Crypto.Protocols.UC.ChannelImpossibility
