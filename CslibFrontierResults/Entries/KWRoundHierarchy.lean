/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.TopDown.RoundHierarchy

/-!
# Collected results: Karchmer–Wigderson round hierarchy and `AC⁰` depth equivalence
-/

register_result "karchmer-wigderson-round-hierarchy-ac0" where
  title := "RoundKWPoly d = AC0Depth d and strict (d + 1)-vs-d Karchmer–Wigderson round hierarchy"
  topic := "communication complexity"
  sources := [
    { paper := Korten2026,
      theorem := "Section 1.1, Lemma 1 (bounded-round KW / bounded-depth circuit equivalence)",
      locator := "arXiv:2609.38677 (open-access copy of ECCC TR26-221), Section 1.1, p. 2" },
    { paper := Hastad1986,
      theorem := "Section 5, §5.1 Theorem 4 and Corollary (fixed constant depth d ≥ 1 Sipser \
        hierarchy with weaker exponent)",
      locator := "Author JAI Press 1989 PDF (largesmalldepth.pdf), Section 5.1, pp. 11–12" }
  ]
  theorems := [
    Cslib.Communication.RoundKWPoly_eq_AC0Depth,
    Cslib.Communication.exists_kwRoundProtocol_sipser_succ,
    Cslib.Communication.two_rpow_le_card_alphabet_of_solvesKW_sipser,
    Cslib.Communication.RoundKWPoly_ssubset_succ,
    Cslib.Communication.RoundKWPoly_ssubset_of_lt
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all five theorems and opened RoundKWPoly, \
    AC0Depth, KWRoundProtocol, and RoundProtocol.SolvesKW against Korten2026 arXiv:2609.38677 \
    (https://arxiv.org/pdf/2609.38677.pdf, SHA-256 cfb94677, §1.1 Lemma 1 p. 2) and Hastad1986 \
    author JAI Press 1989 PDF (https://www.csc.kth.se/~johanh/largesmalldepth.pdf, SHA-256 \
    49bf8033, §5.1 Thm 4 & Corollary pp. 11–12). Historical credits KarchmerWigderson1990 \
    (SIDMA 3(2):255–265), Sipser1983Borel (STOC 1983), and STOC 1986 pagination were not \
    inspected directly and are recorded in scope."
  scope := "Unconditional, nonuniform. Identifies `RoundKWPoly d` (languages admitting `d`-round \
    Karchmer–Wigderson protocols over polynomial-size message alphabets, quantifying over nonempty \
    slices `n ≥ 1`) with `AC0Depth d` for all fixed `d ≥ 1`, and proves the strict hierarchy \
    `RoundKWPoly d ⊂ RoundKWPoly (d + 1)` via explicit `(d + 1)`-round protocols and exponential \
    `d`-round alphabet lower bounds on Sipser trees. Deviations from Hastad1986 §5.1: (a) the \
    exponent in `two_rpow_le_card_alphabet_of_solvesKW_sipser` decays doubly exponentially as \
    `1 / (6 · 2^(d - 1) - 4)` rather than Theorem 4's `1 / (k - 1)` / `2^(m / (12 √(2k) log m))`; \
    (b) the hierarchy holds for fixed constant depths `d ≥ 1` only, not the Corollary's growing \
    depth `f(n) < 3 log n / log log n - ω(...)`. Historical credit: KarchmerWigderson1990 \
    (bounded-depth KW game equivalence) and Sipser1983Borel (Sipser depth hierarchy), both \
    credited in Korten2026 and Hastad1986."
