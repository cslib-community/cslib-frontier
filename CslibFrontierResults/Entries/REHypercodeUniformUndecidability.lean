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
    Cslib.Language.not_computablePred_isHypercode_setOf_dom,
    Cslib.Language.not_computablePred_isUniformCode_setOf_dom
  ]
  review := .recorded
  scope := "Source corrected. Table 9.1 (p. 576) marks L_h (hypercodes) and L_u (uniform codes) \
    as decidable 'always' (remark: 'always finite'). By p. 575 the language L ⊆ X⁺ is given \
    'in some constructive way', and footnote 40 says it 'could be given by a grammar or an \
    acceptor or some other computing device; which type, does not matter as long as the \
    device can be effectively simulated by one of these'. Unrestricted grammars and Turing \
    machines are such devices, and for them both properties are undecidable. Here an r.e. \
    language over a nonempty Primcodable alphabet α is presented by a code c : \
    Nat.Partrec.Code as {w : List α | (c.eval (Encodable.encode w)).Dom} (every r.e. language \
    has such a code, rePred_iff_exists_code), and neither IsHypercode nor IsUniformCode of \
    this language is a ComputablePred of c. The proof is original: Rice's theorem for r.e. \
    sets (Cslib.ForMathlib.ComputablePred.not_computablePred_setOf_dom, from Mathlib's \
    ComputablePred.rice) with the witnesses ∅ (a hypercode and a uniform code) and the words \
    of length 1 or 2 (neither, since they contain a and a a for a letter a). The true part of \
    the row, decidability for regular and context-free L, is the entries \
    regular-hypercode-shuffle-code-decidability, regular-bifix-outfix-decidability and \
    context-free-hypercode-uniform-decidability. The source assumes |X| > 1 (p. 522); here \
    any nonempty alphabet suffices (on the empty alphabet both properties are decidable)."
