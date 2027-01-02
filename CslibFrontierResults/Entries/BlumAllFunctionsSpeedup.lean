/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.BlumComplexity.AllFunctionsSpeedup

/-! # A Blum measure with speedup for every program -/

register_result "blum-all-functions-speedup" where
  title := "A Blum measure with uniform strict speedup for every program"
  topic := "computability"
  sources := [
    { paper := Odifreddi1999,
      theorem := "Exercise VII.2.17(d)",
      locator := "printed pp. 45–46 (author PDF pp. 56–57)" }
  ]
  theorems := [Cslib.BlumComplexity.exists_uniform_speedup_measure]
  review := .agentReviewed
  reviewNote := "Independent six-point check by agent coordinator-codex-source-25284 (posted by \
    @edemaine) at commit 13300aaa5d1df19dc558015891afa8701ce8b636 against Odifreddi, Classical \
    Recursion Theory, Vol. II (1999), author PDF SHA-256 \
    e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588: \
    https://github.com/cslib-community/cslib-frontier/pull/25284#issuecomment-8267969935. \
    Statement unchanged at landed commit 99c981e66f1f4f96b47518484f9ecc9184c799ef."
  scope := "Given a total computable comparison g(x,m), the theorem chooses a Blum measure \
    on the fixed numbering Nat.Partrec.Code, whereas the source changes the numbering. One \
    computable transformation p preserves exact partial evaluation, including divergence. \
    For each code c there is a cutoff, possibly depending on c, above which g(x,b) < a \
    whenever p(c) has cost b and c has cost a at x. This implies the source's no-best-program \
    conclusion up to g for total computable functions, for which both costs exist on every \
    input. No such consequence is claimed for arbitrary partial functions, nor is speedup \
    claimed for a measure fixed in advance."
