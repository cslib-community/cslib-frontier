/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Channels
import CslibFrontier.Computability.Languages.Code.ChannelsDeletion

/-!
# Collected results: channels and error-correcting codes
-/

register_result "p-channels-error-correcting-codes" where
  title := "P-channels and (γ, η)-correcting codes; a (γ, ω)-correcting code with more than one \
    word is (γ, *)-correcting"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 3.1–3.3, conditions P0–P3, Definition 4.1 (η ∈ {*, ω}), \
        Proposition 4.1 (first statement, η = ω), the noiseless-channel remark (p. 524)",
      locator := "Section 3, pp. 522–524; Section 4, pp. 531–533" }
  ]
  theorems := [
    Cslib.Language.Channel.IsOmegaCorrecting.isCorrecting,
    Cslib.Language.Channel.isPChannel_noiseless,
    Cslib.Language.Channel.not_isContextIndependent_identity
  ]
  corollaries := [
    Cslib.Language.Channel.IsContextIndependent.mem_outputs_self,
    Cslib.Language.Channel.IsCorrecting.isDetecting,
    Cslib.Language.Channel.IsOmegaCorrecting.isOmegaDetecting,
    Cslib.Language.Channel.isCorrecting_noiseless_iff,
    Cslib.Language.Channel.isDetecting_noiseless_iff,
    Cslib.Language.Channel.isOmegaCorrecting_noiseless_iff,
    Cslib.Language.Channel.isOmegaDetecting_noiseless_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21289 at commit \
    e218ce283b against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    516–519, 522–524, 530–535 and 597 from rendered page images; scan SHA-256 10c9ada5…a83bab); it \
    confirmed that the literal noiseless channel of p. 524 violates P2 and accepted the \
    position-free noiseless channel, the restriction to finite and right-infinite schemata and \
    Proposition 4.1 under P2 alone: \
    https://github.com/cslib-community/cslib-frontier/pull/21289#issuecomment-7988866087; delta \
    re-check by claude-source-21289-delta at commit 2437fe1825 after the IsDeletion fix: \
    https://github.com/cslib-community/cslib-frontier/pull/21289#issuecomment-7989888041; agent \
    review, not human review."
  scope := "Formalizes the channel model of §3 on instances of finite and right-infinite word \
    schemata (𝓘(X^{≤ω}) instead of 𝓘(X^♦)): a channel is a relation on instances [w, n] \
    (`WordInstance`, with all instances of the empty schema identified, as they are all the \
    empty map), with stationarity, output sets ⟨y⟩_γ, γ-admissible factorizations \
    (Definition 3.2), conditions P0–P3 and P-channels (Definition 3.3), and (γ, η)-detecting \
    and -correcting codes (Definition 4.1) for η = * and η = ω. Conditions P1 \
    (HasAdmissibleFactorizations) and P2 (IsContextIndependent) are stated in unguarded \
    (total-input) form, omitting the S(π₂(γ)) input-domain guards of p. 523; they coincide with \
    p. 523 for total-input channels such as IsPChannel (via forall_exists_output), while the \
    input-guarded forms Channel.inputs, HasAdmissibleFactorizationsOnInputs, and \
    IsContextIndependentOnInputs are in HomophonicChannels.lean (entry \
    homophonic-channel-correcting). The output factors in P1 are finite words, which P0 \
    guarantees. Proves Proposition 4.1 for η = ω (a (γ, ω)-correcting language with more than \
    one word is (γ, *)-correcting) under unguarded (total-input) P2 (hence for all P-channels; \
    under p. 523's input-guarded P2, the call with empty prefix u = [] and suffix w = a^ω \
    additionally requires both [] and a^ω to lie in γ.inputs together with acceptance of the \
    concatenation at the actual transmission time, where acceptance of K's ω-messages at that \
    time or by stationarity supplies the suffix and concatenation guards while [] still needs its \
    own guard, e.g. from P3 / Channel.EmptyToEmpty as in a P-channel). Finding: the relation \
    {(y | y)} that p. 524 calls the noiseless \
    channel violates P2 (with v = λ, P2 forces ([w, n'] | [w, n]) for all n, n'); the noiseless \
    channel used here ignores positions, has the same output sets {y}, and is a P-channel; for \
    it the correcting and detecting codes are exactly the codes and the ω-codes (our sanity \
    check). Also: unguarded P2 and P3 (hence P-channels) give y ∈ ⟨y⟩_γ for all y (under \
    input-guarded P2, y ∈ ⟨y⟩_γ requires y ∈ γ.inputs), so correcting codes are detecting \
    (not stated in the chapter). Not \
    formalized: −ω and ζ messages, hence the −ω case of Proposition 4.1 and its second \
    statement (ζ). Definitions 4.2–4.4 and Remark 4.1 for η = * are in \
    channel-synchronization-decodability."

register_result "deletion-channel-correcting-examples" where
  title := "The deletion channel δ(m, l) and the examples of correcting codes for it"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 4.1(1)–(3), the remark after Proposition 4.1, SID channels",
      locator := "Section 4, pp. 530–534; Section 12, p. 597" }
  ]
  theorems := [
    Cslib.Language.Channel.isOmegaCorrecting_deletion_zeros,
    Cslib.Language.Channel.not_isCorrecting_deletion_zeros,
    Cslib.Language.Channel.not_isCorrecting_deletion_zeroOne_oneZero,
    Cslib.Language.Channel.not_isCorrecting_deletion_example412,
    Cslib.Language.Channel.outputs_deletion_zeroZeroZeroOne,
    Cslib.Language.Channel.outputs_deletion_zeroOneZeroOneOne
  ]
  corollaries := [
    Cslib.Language.Channel.mem_outputs_deletion_example411,
    Cslib.Language.Channel.outputs_deletion_one_of_length_le,
    Cslib.Language.Channel.isStationary_deletion,
    Cslib.Language.Channel.preservesFiniteness_deletion,
    Cslib.Language.Channel.emptyToEmpty_deletion,
    Cslib.Language.Channel.mem_outputs_deletion_self
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21289 at commit \
    e218ce283b against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    516–519, 522–524, 530–535 and 597 from rendered page images; scan SHA-256 10c9ada5…a83bab); it \
    accepted δ(m, l) as our own formalization of the chapter's informal description and checked \
    every witness of Example 4.1(1)–(3) and the remark after Proposition 4.1: \
    https://github.com/cslib-community/cslib-frontier/pull/21289#issuecomment-7988866087; delta \
    re-check by claude-source-21289-delta at commit 2437fe1825 after the IsDeletion fix: \
    https://github.com/cslib-community/cslib-frontier/pull/21289#issuecomment-7989888041; agent \
    review, not human review."
  scope := "Defines the deletion channel δ(m, l) as our formalization of the chapter's informal \
    description of SID channels (p. 534, p. 597; the formal semantics is in its reference \
    [59], not checked): the output is the input with the letters at a set D of positions \
    deleted, at most m positions of D in any l consecutive integers, received at any time. \
    The output sets ⟨0001⟩ and ⟨01011⟩ of Example 4.1(3) for δ(1, 5) are checked; they \
    confirm that windows extend beyond the word ends. Proves Example 4.1(1) ({01, 10} is not \
    (δ(1, 4), *)-correcting), the counterexample of Example 4.1(2), and the remark after \
    Proposition 4.1 ({000000} is (δ(1, 6), ω)- but not (δ(1, 6), *)-correcting, so |K| > 1 is \
    needed). δ(m, l) is shown stationary, to satisfy P3 and to accept every input, and to \
    satisfy P0 when m < l (for m ≥ l it can delete a whole infinite tail). \
    P1 and P2 for δ(m, l) with m < l are in deletion-channel-p-channel. Not formalized: \
    insertion and substitution channels and their combinations, Theorems 4.1 [59] and 4.2 [70], \
    and the claim of Example 4.1(3) that K is (γ, ζ)-correcting. The disjointness claim of \
    Example 4.1(2), the (γ, ω)-correctness claim of Example 4.1(3) and Example 4.1(4) are in \
    deletion-channel-example-4-1-claims."
