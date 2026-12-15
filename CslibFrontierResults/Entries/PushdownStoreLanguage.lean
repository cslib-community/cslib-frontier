/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.MPDA.StoreLanguage
import CslibFrontier.Computability.Automata.DPDA.StoreLanguage

/-! # Regularity of pushdown store languages -/

register_result "autebert-berstel-boasson-pushdown-store-regular" where
  title := "Regularity of pushdown store languages on accepting runs"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997, theorem := "Theorem 5.3",
      locator := "Vol. 1, Ch. 3, §5.3, p. 151; author chapter copy 1997CFLPDA.pdf \
        (SHA-256 937f794b), §5.3, pp. 42–44 \
        (Theorem 5.3 on p. 42; Lemmas 5.1–5.2 on pp. 42–44; §5.1 pdm/pda and acceptance \
        modes on pp. 29–31; §5.2 dpda on pp. 34–35)" }
  ]
  theorems := [Cslib.Automata.MPDA.isRegular_acceptingRunStacks]
  corollaries := [
    Cslib.Automata.MPDA.isRegular_reachableStacks,
    Cslib.Automata.MPDA.isRegular_coaccessibleStacks,
    Cslib.Automata.MPDA.isRegular_acceptingRunStacks_of_mode,
    Cslib.Automata.MPDA.isRegular_acceptingRunStacks_acceptor,
    Cslib.Automata.DPDA.isRegular_acceptingRunStacks,
    Cslib.Automata.DPDA.isRegular_acceptingRunStacks_finalState
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent primary-source check by sc-rev-7 on 2026-12-12 \
    at 41a36fbc7578 (automated agent check, 0 human reviews, not human review; \
    https://github.com/cslib-community/cslib-frontier/pull/15643#issuecomment-7650947136). \
    Verified Theorem 5.3, Lemmas 5.1–5.2, and opened MPDA/DPDA definitions against author \
    chapter copy 1997CFLPDA.pdf (SHA-256 937f794b), §5.1–§5.3; printed Springer Handbook \
    Vol. 1, Ch. 3, pp. 111–174 pagination was not directly inspected."
  scope := "Proves that for any finite-control single-stack pushdown automaton \
    `M : MPDA 1 State Symbol Γ` (over arbitrary `Symbol` and `Γ`, with primitive `nop`, `push`, \
    and `pop` stack operations) and any regular per-state families \
    `init final : State → Language Γ` of initial and accepting stack languages, both per-state \
    accessible stacks (`reachableStacks`) and per-state co-accessible stacks \
    (`coaccessibleStacks`) are regular, hence the pushdown store language `acceptingRunStacks` of \
    stacks occurring on accepting runs is regular. Bundles all four standard acceptance modes of \
    Section 5.1 (final states, empty store, final states with empty store, and topmost stack \
    symbols) in `MPDA.AcceptanceMode` and specializes directly to `MPDA`'s empty-store-and-final-\
    state `Acceptor` convention as well as finite `DPDA`s with multi-symbol replace-top \
    transitions (`DPDA.isRegular_acceptingRunStacks` and \
    `DPDA.isRegular_acceptingRunStacks_finalState`). Uses top-first `List Γ` stack order, which \
    is equivalent to the source's bottom-first convention under `Language.IsRegular.reverse_iff`."
