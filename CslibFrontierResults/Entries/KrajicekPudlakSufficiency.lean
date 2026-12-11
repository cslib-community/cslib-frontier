/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.ProofSystem.KrajicekPudlak

/-!
# Collected results: Krajíček–Pudlák (1989) optimal and p-optimal proof systems from `NE = coNE`
and `E = NE`
-/

register_result "krajicek-pudlak-optimal-proof-system-sufficiency" where
  title := "Krajíček–Pudlák: NE = coNE implies an optimal proof system and E = NE implies a \
    p-optimal proof system for UNSAT"
  topic := "proof complexity"
  sources := [
    { paper := KrajicekPudlak1989,
      theorem := "Theorem 2.1(i)–(ii) (NEXP = coNEXP → (2) and EXP = NEXP → (7), where §1 \
        defines EXP/NEXP as time 2^{O(n)})",
      locator := "Journal of Symbolic Logic 54(3), 1989, author scan scan10.pdf (17 pp., \
        SHA-256 b7139873), §1 p. 1066 (PDF p. 4), §2 pp. 1066–1067 (Thm. 2.1 p. 1067 / PDF \
        p. 5), §3 Part 2 pp. 1069–1072 (PDF pp. 7–10)" },
    { paper := Krajicek2019,
      theorem := "Problem 2.3 (Optimality problem)",
      locator := "arXiv:1909.03691v1 (9 Sep 2019, 12 pp., SHA-256 6ed91e27), Section 2, pp. 7–8" }
  ]
  theorems := [
    Cslib.Complexity.ProofSystem.exists_isOptimal_UNSAT_of_NE_eq_coNE,
    Cslib.Complexity.ProofSystem.exists_isPOptimal_UNSAT_of_E_eq_NE
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against KrajicekPudlak1989 https://karlin.mff.cuni.cz/~krajicek/scan10.pdf (17 pp., \
    SHA-256 b7139873, §1 p. 1066 / PDF p. 4, §2 Thm. 2.1 pp. 1066–1067 / PDF pp. 4–5, §3 Part 2 \
    pp. 1069–1072 / PDF pp. 7–10) and Krajicek2019 https://arxiv.org/pdf/1909.03691v1 (12 pp., \
    SHA-256 6ed91e27, §2 Problem 2.3 pp. 7–8). Verified ProofSystem, IsOptimal, IsPOptimal, E, \
    NE, exists_isOptimal_UNSAT_of_NE_eq_coNE, and exists_isPOptimal_UNSAT_of_E_eq_NE."
  scope := "Cook–Reckhow propositional proof systems (Cslib.Complexity.ProofSystem encCNF UNSAT) \
    and native multi-tape E encBits / NE encBits (matching Krajíček–Pudlák §1 p. 1066, which \
    writes EXP / NEXP for deterministic / nondeterministic time 2^{O(n)}). Proves directly via \
    clocked universal Turing simulation and a binary-budget soundness language GoodDesc that \
    NE = coNE yields an optimal proof system (IsOptimal) and E = NE yields a p-optimal proof \
    system (IsPOptimal). Accepted deviation: Krajíček–Pudlák state Theorem 2.1 for propositional \
    tautologies TAUT, whereas Lean formalizes unsatisfiable CNF formulas UNSAT under encCNF \
    (matching CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean). First-order \
    arithmetic consistency equivalences (1) ↔ (2) and (6) ↔ (7) of Theorem 2.1 are not \
    formalized here."
