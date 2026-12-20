/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularIntercode

/-!
# Collected results: deciding intercodes of index `n` for regular languages
-/

register_result "regular-intercode-decidability" where
  title := "Decidability of intercodes of index n for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_inter_n, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; class defined on p. 554" }
  ]
  theorems := [
    Cslib.Language.isIntercode_accepts_iff
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, and every n (including n = 0; the source takes \
    n ≥ 1, p. 516), the computable instance \
    Cslib.Language.instDecidableIsIntercodeAccepts decides IsIntercode n M.accepts \
    (condition C_inter_n of p. 554 on X⁺, with [] ∉ K). The procedure checks M.start ∉ M.accept \
    and the emptiness of an explicit DFA over α × Bool × Bool whose flags guess the two \
    factorizations u₁⋯uₙ₊₁ = w₁ v₁⋯vₙ w₂ (isIntercode_accepts_iff), i.e. emptiness of \
    K^{n+1} ∩ X⁺KⁿX⁺; it is not taken from the source, which cites [125] and gives no \
    procedure. Not formalized: the row's undecidability entry for linear languages ([61]) and \
    the separate row L_inter (intercodes of some index; decidable for regular languages by \
    [61]). The source assumes an alphabet with |X| > 1 (p. 522); the result here holds for \
    every finite alphabet."
