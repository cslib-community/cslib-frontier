/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HypercodeUniformUndecidable

/-!
# Collected results: hypercodes and uniform codes are undecidable for r.e. languages
-/

register_result "re-hypercode-uniform-undecidability" where
  title := "Undecidability of hypercodes and uniform codes for recursively enumerable languages \
    (source corrected)"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_h, L_u: decidable always, always finite), corrected for \
        languages given by Turing machines",
      locator := "Vol. 1, Ch. 8, §9, p. 576; p. 575 and footnote 40" }
  ]
  theorems := [
    Cslib.Language.not_computablePred_isHypercode_setOf_ne_nil_dom,
    Cslib.Language.not_computablePred_isUniformCode_setOf_ne_nil_dom
  ]
  corollaries := [
    Cslib.Language.not_computablePred_isUniformCode_setOf_dom
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks (Claude Code, within the authoring \
    fleet; not human review) against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; \
    scan SHA-256 10c9ada5…a83bab), read from rendered page images. Full check by claude-source-t91 \
    at commit c72780a989, pp. 522, 552–554 and 574–577: FAIL, because the theorems then admitted \
    presentations of languages containing the empty word while p. 575 takes L ⊆ X⁺ \
    (https://github.com/cslib-community/cslib-frontier/pull/26151#issuecomment-8303767990). After \
    the fix, delta re-check by claude-source-t91-r2 at commit df8ffd9bc7, the merged head of \
    #26151 (merge commit a6f4d959cb), pp. 552–554, 575 and 576: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/26151#issuecomment-8303915933). The \
    outside-fleet review of #26151 was a code review, not a source check. This entry file and the \
    modules it imports are byte-identical between commit df8ffd9bc7 and main at commit e1f62b7762."
  scope := "Source corrected. Table 9.1 (p. 576) marks L_h (hypercodes) and L_u (uniform codes) \
    as decidable 'always' (remark: 'always finite'). By p. 575 the language L ⊆ X⁺ is given \
    'in some constructive way', and footnote 40 says it 'could be given by a grammar or an \
    acceptor or some other computing device; which type, does not matter as long as the \
    device can be effectively simulated by one of these'. Unrestricted grammars and Turing \
    machines are such devices, and for them both properties are undecidable; the same page \
    says so itself for the hypercode question ('Clearly, in this generality, the question is \
    undecidable.'), so the table entry contradicts p. 575. Here an r.e. language L ⊆ X⁺ over \
    a nonempty Primcodable alphabet α is presented by a code c : Nat.Partrec.Code as \
    {w : List α | w ≠ [] ∧ (c.eval (Encodable.encode w)).Dom}; every r.e. L ⊆ X⁺ arises this \
    way (rePred_iff_exists_code) and every presented language lies in X⁺. Neither \
    IsHypercode nor IsUniformCode of this language is a ComputablePred of c. The proof is \
    original: Rice's theorem for r.e. sets \
    (Cslib.ForMathlib.ComputablePred.not_computablePred_setOf_dom, from Mathlib's \
    ComputablePred.rice) with the witnesses ∅ (a hypercode and a uniform code) and the words \
    of length 1 or 2 (neither, since they contain a and a a for a letter a). The source \
    assumes |X| > 1 (p. 522); here any nonempty alphabet suffices, and a nonempty alphabet is \
    needed, since on the empty alphabet the only language L ⊆ X⁺ is ∅. The corollary \
    not_computablePred_isUniformCode_setOf_dom treats presentations that may contain the \
    empty word ({w | (c.eval (Encodable.encode w)).Dom}): there uniform codes stay \
    undecidable over every alphabet, including the empty one, since ∅ is a uniform code and \
    {ε} is not; hypercodes do not, since on the empty alphabet ∅ and {ε} are both hypercodes. \
    The true part of the row, decidability for regular and context-free L, is the entries \
    regular-hypercode-shuffle-code-decidability, regular-bifix-outfix-decidability and \
    context-free-hypercode-uniform-decidability."
