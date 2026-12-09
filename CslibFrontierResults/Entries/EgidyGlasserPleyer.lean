/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.QPrimeWithoutQ

/-! # Egidy, Glaßer and Pleyer: a relativization barrier for Q versus Q′ -/

register_result "egp-q-prime-without-q-oracle" where
  title := "There is an oracle relative to which Q′ holds but Q fails"
  topic := "structural complexity"
  sources := [
    { paper := EgidyGlasserPleyer2026, theorem := "Theorem 58",
      locator := "arXiv:2612.11447v1, §3, pp. 15–24" }
  ]
  theorems := [
    Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_not_propositionQ,
    Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_prefixSearchProblem
  ]
  review := .recorded
  scope := "Theorem 58: an oracle O with Q′ relative to O and Q failing relative to O (first \
    theorem); the second gives the witness, the search problem S′^O in TFNP relative to O (its \
    solutions have length min(n, ⌈log₂ n⌉²) for every oracle) but not solvable in polynomial \
    time relative to O. Q and Q′ are the library's PropositionQ and \
    PropositionQ' (FFNR). The source's enumerations of polynomial-time oracle transducers and \
    nondeterministic machines are clocked oracle machines, with nondeterministic machines as \
    verifiers whose accepting paths are certificates. Lemma 57 (Glock–Sudakov, ratio 6) is \
    replaced by Alon's Local-Lemma bound for overlapping parts (ratio 22), which changes only the \
    constants of Definition 65. Gaps in the preliminary report are fixed in the proof (Claims 34, \
    39, 74, rule A1b, and the set Q̂ of the proof of Claim 71); see the module docstrings."
