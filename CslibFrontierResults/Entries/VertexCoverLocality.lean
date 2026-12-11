/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.Locality

/-! # `k`-Vertex-Cover in a local AC⁰ class -/

register_result "vertex-cover-local-ac0" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: (log n)^C-Vertex-Cover is in AC⁰ of \
    size m^(1+o(1)) with at most one oracle gate, of fan-in at most (log n)^(4C)"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 63, [OS18] k-Vertex-Cover bullet",
      locator := "ECCC TR19-168, Appendix A.2, p. 52; Section 2.5, Definition 11, p. 13" },
    { paper := OliveiraSanthanam2018, theorem := "Theorem 33 (proof)",
      locator := "ECCC TR18-139, Section 4.1" }
  ]
  theorems := [
    Cslib.Complexity.VertexCover.localAC0Class_edgeWords
  ]
  scope := "Unconditional, nonuniform. For every C ∈ ℕ, graphs on n vertices given by their m = \
    choose(n, 2) edge bits, and k = (log₂ n)^C (floor logarithm): one fixed oracle and circuits of \
    depth 48C + 21 (every gate counted) over unbounded fan-in AND, OR, NOT and oracle gates, with \
    at most one oracle gate, of fan-in at most (log₂ n)^(4C), and at most S(m) gates, where S(m) ≤ \
    m^(1+ε) for every ε > 0 and all large m. One depth serves every ε, which gives the source's \
    m^(1+ε_d) with ε_d → 0 at every depth d ≥ 48C + 21. The kernelization is used for C ≥ 1; at \
    C = 0, where k = 1, the circuit has no oracle gate. Size counts gates (Oliveira–Santhanam, \
    Section 2); no wire bound is claimed. Lengths not of the form choose(n, 2) are rejected; no \
    complexity bound on the oracle is claimed."
