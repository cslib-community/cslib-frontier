/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.CliqueLocality
import CslibFrontier.Computability.Kolmogorov.MKtP.Locality
import CslibFrontier.Computability.MCSP.XorLocality

/-!
# Collected results: the upper halves of the locality barrier
-/

register_result "chen-et-al-locality-upper-bound-mktp" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: MKtP at subpolynomial thresholds has \
    almost linear-size AND-O-XOR oracle circuits with small oracle fan-in"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 39 (A1O)",
      locator := "ITCS 2020, Section 5.1.1, p. 70:26; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.Kolmogorov.localAndXorClass_MKtPAt]
  scope := "Unconditional, nonuniform. For every threshold s with s N ≤ N^ε at all large N for \
    each ε > 0, one oracle language and, at each length N, a conjunction of at most N/2 + 1 \
    oracle gates, whose arguments are parities of the input and constants, decides Kt ≤ s N. Each \
    oracle gate has fan-in at most s N + 6·size N + 6 (size is the bit length), and the number of \
    leaves is at most N^(1+ε) at all large N, for each ε > 0. The source's promise problem \
    MKtP[n^c, 2n^c] with N = 2^n, circuits of N^1.01 gates and oracle fan-in poly(n), is the case \
    s N = (log₂ N)^c with fewer no-instances; the gates are at most the leaves plus the oracle \
    gates plus one. No complexity bound on the oracle is claimed."

register_result "chen-et-al-locality-upper-bound-mcsp" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: MCSP at size 2^o(n) has almost \
    linear-size Formula-XOR oracle circuits with oracle fan-in N^o(1)"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 43 (B1O)",
      locator := "ITCS 2020, Section 5.1.2, p. 70:28; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.GapMCSP.localAndXorClass_yesSet]
  scope := "Unconditional, nonuniform. For every size bound s = 2^o(n) \
    (SubexponentiallyBounded s), one oracle language and, at each length N, a conjunction of at \
    most N/2 + 1 oracle gates, whose arguments are parities of the input and constants, decides \
    whether the word is the truth table of a function of circuit complexity at most s n, where N \
    = 2^n (De Morgan basis of the library). For each ε > 0, at all large N the oracle gates have \
    fan-in at most N^ε and there are at most N^(1+ε) leaves. The source's promise problem \
    MCSP[2^(n^(1/3)), 2^(n^(2/3))], Formula-XOR circuits of size N^1.01 with oracle gates of \
    fan-in N^ε right above the parity leaves, is the case s n = ⌊2^(n^(1/3))⌋ with fewer \
    no-instances, the conjunction read as a formula. No complexity bound on the oracle is \
    claimed."

register_result "chen-et-al-locality-upper-bound-large-clique" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: (n − k)-Clique for k = (log n)^C has \
    almost linear-size constant-depth oracle circuits with one small oracle gate"
  topic := "circuit complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 50 (E1O)",
      locator := "ITCS 2020, Section 5.1.5, p. 70:33; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.Complexity.VertexCover.localAC0Class_largeCliqueWords]
  scope := "Unconditional, nonuniform. For every C and every depth d ≥ 48C + 22 (negations \
    counted), there is a size bound S with S m ≤ m^(1+ε) at all large m for each ε > 0 such that \
    (n − (log₂ n)^C)-Clique, on the m = n(n−1)/2 edge bits of a graph on n vertices, has \
    circuits of depth d with at most S m gates and at most one oracle gate, of fan-in at most \
    (log₂ n)^(4C). The source states size m^(1+ε_d) with ε_d → 0 as d grows; here one S serves \
    all these depths. Words whose length is not a number of edges are rejected. No complexity \
    bound on the oracle is claimed."
