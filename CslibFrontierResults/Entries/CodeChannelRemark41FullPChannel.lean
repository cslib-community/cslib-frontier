/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationFullPChannel
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaOnesInsertionPChannel

/-!
# Collected results: Remark 4.1 fails for P-channels in the sense of Definition 3.3
-/

register_result "channel-remark-4-1-full-p-channel-counterexample" where
  title := "Remark 4.1 fails for P-channels in the sense of Definition 3.3 (all word \
    schemata), η = *"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η = *), over P-channels (Definition 3.3)",
      locator := "Section 2, pp. 516–519; Section 3, pp. 522–524 (Definitions 3.1–3.3); \
        Section 4, p. 531 (Definition 4.1), p. 538 (Definition 4.4, Remark 4.1)" }
  ]
  theorems := [
    Cslib.Language.FullChannel.exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable
  ]
  corollaries := [
    Cslib.Language.FullChannel.isPChannel_insertOnesEvenTail,
    Cslib.Language.FullChannel.hasAdmissibleFactorizations_insertOnesEvenTail,
    Cslib.Language.FullChannel.isContextIndependent_insertOnesEvenTail,
    Cslib.Language.FullChannel.insertOnesEvenTail_atTime_iff,
    Cslib.Language.FullChannel.isCorrecting_insertOnesEvenTail,
    Cslib.Language.FullChannel.isRightDecodable_insertOnesEvenTail
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check (Claude Code, within the authoring \
    fleet; not human review) by claude-source-r41 of this entry as on main at commit 9415c6744d, \
    against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 516–519, 522–525, 531 and 538 read from rendered page images: \
    PASS (https://github.com/cslib-community/cslib-frontier/pull/26146#issuecomment-8303628494). \
    Since commit 9415c6744d this entry's statement and theorem lists are unchanged. #26146 (merged \
    as commit 0791f400c6) changed only the last sentence of its scope, to point to \
    channel-remark-4-1-full-p-channel-counterexample-le-omega, a change the same check read at \
    commit 1f0d8475f3; in the imported modules it added the η = ≤ω theorems, rewrote the module \
    documentation of ChannelSynchronizationFullPChannel.lean and moved two helper lemmas into \
    shared modules, with no existing statement changed. Checked against main at commit e1f62b7762."
  scope := "Original counterexample (source corrected), on the model of Definitions 3.1–3.3 on the \
    instances of all word schemata (FullChannel, index sets finite, ω, −ω and ζ; entries on that \
    model: deletion-channel-all-schemata-p0-p2-p3 and deletion-channel-all-schemata-p-channel) and \
    the definitions of channel-synchronization-decodability (η = *). Remark 4.1 of the source (p. \
    538, no proof given) says that, with K, η, γ, x, u, w and w' as in Definition 4.4, if K is \
    right (γ, η)-decodable then (x)(w') is γ-admissible for (u)(w); the source assumes P-channels \
    throughout §4. The original channel insertOnesEvenTail over Bool inserts finitely many 1s into \
    a nonempty input; if the input ends with 0 and the output thus with 0 1^k, the output is \
    received at the time of sending, at any time if k = 0, and one time unit late if k is even; \
    otherwise at any time. Time differences are those of the instance origins (p. 517). It is a \
    P-channel in the sense of Definition 3.3 on all word schemata: stationary, accepts every \
    input, and satisfies P0–P3 in the unguarded form of the model (P1 with factorizations taken up \
    to ∼, as in Definition 2.1, p. 519): the output factorization cuts just after the images of \
    the last letters of the input factors. Definitions 4.1, 4.4 and 3.2 for finite messages are \
    applied to the part γ.toChannel of the channel on finite and right-infinite schemata. The code \
    {0} is (γ, *)-correcting and right (γ, *)-decodable with every positive delay; for every d ≥ \
    1, u = u' = 0, x = 01, v = 0^d (d codewords), y = 0^d 1, w = 0^d and w' = 0^d 11 satisfy all \
    hypotheses of Definition 4.4, but x w' = 0 1 0^d 11 is received one time unit late while 01 is \
    never received one time unit late for 0, so (x)(w') is not γ-admissible for (u)(w). The \
    erratum is relative to the time convention of Definition 3.2 as printed (p. 523), in which \
    every block is checked at the times of the whole words; the source warns that time is not \
    physical time (p. 524), and if block times were shifted by position, the hypothesis that \
    (x)(y) is admissible for (u)(v) would already fail. This removes the limitation of \
    channel-remark-4-1-p-channel-counterexample, whose channel acts on 𝓘(X^{≤ω}) only and has no \
    extension to a Definition 3.3 P-channel; the corrected statement (the remark up to times, over \
    every channel) is recorded there. Definition 4.4 takes d ∈ ℕ, the positive integers (p. 516); \
    d = 0 is not covered. The η = ≤ω reading for this channel is \
    channel-remark-4-1-full-p-channel-counterexample-le-omega."

register_result "channel-remark-4-1-full-p-channel-counterexample-le-omega" where
  title := "Remark 4.1 fails for P-channels in the sense of Definition 3.3 (all word \
    schemata), η = ≤ω"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η = ≤ω), over P-channels (Definition 3.3)",
      locator := "Section 2, pp. 516–519; Section 3, pp. 522–524 (Definitions 3.1–3.3); \
        Section 4, p. 531 (Definition 4.1), p. 538 (Definition 4.4, Remark 4.1)" }
  ]
  theorems := [
    Cslib.Language.FullChannel.exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega
  ]
  corollaries := [
    Cslib.Language.FullChannel.isCorrectingLeOmega_insertOnesEvenTail,
    Cslib.Language.FullChannel.isRightDecodableLeOmega_insertOnesEvenTail
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check (Claude Code, within the authoring \
    fleet; not human review) by claude-source-r41 at commit 1f0d8475f3, a head of #26146, against \
    JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 516–519, 522–525, 531 and 538 read from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/26146#issuecomment-8303628494). The \
    only later change in #26146, up to its merged head 5d314e6e62 (merge commit 0791f400c6), \
    removed an unused private import, a delta approved by orbitingflea in code review \
    (https://github.com/cslib-community/cslib-frontier/pull/26146#pullrequestreview-6590650977). \
    After the check the scope names the module and entry of the Definition 4.4 predicate in the ≤ω \
    case (ChannelDecodingOmega, channel-decodability-example43), wording the checker suggested as \
    an optional point; no new mathematical claim. This entry's statements and the modules they \
    import are byte-identical between commit 5d314e6e62 and main at commit e1f62b7762, except for \
    the new lemma FullChannel.IsCorrecting.toChannel added to ChannelsAnySchemaCorrecting.lean by \
    #26124, with no existing statement changed."
  scope := "Original counterexample (source corrected), the η = ≤ω companion of \
    channel-remark-4-1-full-p-channel-counterexample: same model (Definitions 3.1–3.3 on the \
    instances of all word schemata, FullChannel), same channel insertOnesEvenTail, a P-channel in \
    the sense of Definition 3.3, and the definitions used by channel-synchronization-le-omega for \
    η = ≤ω (Definition 4.4 is IsRightDecodableLeOmega of ChannelDecodingOmega, registered in \
    channel-decodability-example43; Definitions 4.1(b) and 4.4 with finite or right-infinite \
    messages, admissibility Channel.IsAdmissibleForTail), applied to the part γ.toChannel of the \
    channel on finite and right-infinite schemata. Remark 4.1 of the source (p. 538, no proof \
    given) covers η ∈ {*, ≤ω} (Definition 4.4). The code {0} is (γ, ≤ω)-correcting and right (γ, \
    ≤ω)-decodable with every positive delay: the outputs on 0^ω are exactly the right-infinite \
    words that are 0 from some position on, since the timing condition does not constrain inputs \
    without a last letter, so a suffix of an output on 0^ω is again an output on 0^ω. For every d \
    ≥ 1 the finite data of the η = * entry (u = u' = 0, x = 01, v = 0^d, y = 0^d 1, w = 0^d, w' = \
    0^d 11) satisfy all hypotheses of Definition 4.4 for η = ≤ω, and (x)(w') is not γ-admissible \
    for (u)(w). The erratum is relative to the time convention of Definition 3.2 as printed (p. \
    523), as in the η = * entry. Definition 4.4 takes d ∈ ℕ, the positive integers (p. 516); d = 0 \
    is not covered."
