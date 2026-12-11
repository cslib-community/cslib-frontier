/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic

/-!
# Fixed-depth `TC⁰` iterated addition, multiplication, and modular subset products
-/

register_result "tc0-iterated-addition" where
  title := "Iterated integer addition in fixed-depth polynomial-wire TC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Section 5.1, Lemma 5.1 (iterated sum by constant-depth threshold circuits)",
      locator := "Author PDF (thresh.pdf, Duke CS / srtate.github.io), §5.1, p. 6" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_iteratedAdd_circuit
  ]
  review := .recorded
  reviewNote := "Primary open-access PDF for ReifTate1992 (thresh.pdf, SHA-256 7790120e) inspected \
    by author for locator recording; historical credits ChandraStockmeyerVishkin1984 and \
    Vollmer1999 are paywalled and omitted from sources; awaits independent non-author source check."
  scope := "Nonuniform unweighted threshold circuits over Threshold.signature (tracking both \
    Circuit.size and Circuit.totalFanIn). For all m, w, outW : ℕ, computes the first outW bits of \
    the sum of m unsigned w-bit integers (iteratedAddVal m w) in fixed depth ≤ 14 with explicit \
    polynomial gate and wire bounds via radix-block reduction and depth-3 carry lookahead \
    (historically ChandraStockmeyerVishkin1984; textbook account Vollmer1999, paywalled). \
    ReifTate1992 Lemma 5.1 gives size O(n m^(1+ε)) and depth O(1/ε) for polytime-uniform circuits; \
    the explicit construction here is nonuniform with no uniformity or runtime claim."

register_result "tc0-iterated-multiplication" where
  title := "Nonuniform CRT iterated integer multiplication in fixed-depth TC⁰ and TC0Wires"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Theorem 3.2, Corollary 3.3, and Section 5.1, Lemma 5.5 (constant-depth \
        threshold circuits for iterated integer product)",
      locator := "Author PDF (thresh.pdf, Duke CS / srtate.github.io), §3 p. 4, §5.1 pp. 8–9" },
    { paper := BeameCookHoover1986,
      theorem := "Section 4 Theorem 4.2, Section 5 Lemma 5.1 and Theorems 5.2–5.3, and Section 8 \
        Theorem 8.2 (CRT iterated integer product)",
      locator := "SIAM J. Comput. 15(4):994–1003 (1986), author copy \
        (homes.cs.washington.edu/~beame/papers/division.pdf), §4 pp. 996–997, §5 pp. 997–999, \
        §8 p. 1001" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_iteratedMul_circuit,
    Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0Wires,
    Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for ReifTate1992 (thresh.pdf, SHA-256 7790120e) and \
    BeameCookHoover1986 (division.pdf, SHA-256 ea9036f7) inspected by author for locator \
    recording; awaits independent non-author source check."
  scope := "Nonuniform unweighted threshold/majority circuits (Threshold.signature, TC0Wires \
    bounding Circuit.totalFanIn, and TC0 bounding Circuit.size). For all m, w, outW : ℕ, \
    exists_iteratedMul_circuit computes the first outW bits of the product of m unsigned w-bit \
    integers (iteratedMulVal m w) in fixed depth ≤ 48 and polynomial gates and wires via the first \
    m * w + 1 primes (Nat.le_card_primesLE_mul_log), discrete-log tables modulo each prime, and \
    CRT reconstruction. iteratedMulLanguage_mem_TC0Wires and iteratedMulLanguage_mem_TC0 prove \
    TC0Wires / TC0 membership (depth ≤ 52) for the square-block bit-indexed decision encoding \
    iteratedMulLanguage (k = Nat.sqrt (N / 2), rejecting out-of-range bit indices). \
    BeameCookHoover1986 proves P-uniform O(log n)-depth fan-in-2 Boolean circuits and ReifTate1992 \
    proves P-uniform constant-depth threshold circuits; the Lean circuit family iteratedMulCircuit \
    is noncomputable and nonuniform with no uniformity or running-time claim."

register_result "tc0-fixed-modulus-subset-product" where
  title := "Fixed-modulus Barrett reduction and fixed-modulus subset products in fixed-depth TC⁰"
  topic := "circuit complexity"
  sources := [
    { paper := ReifTate1992,
      theorem := "Corollary 3.3 and Section 5.1, Lemma 5.5 (constant-depth threshold circuits for \
        fixed-modulus reduction and modular iterated product)",
      locator := "Author PDF (thresh.pdf, Duke CS / srtate.github.io), §3 p. 4, §5.1 pp. 8–9" },
    { paper := BeameCookHoover1986,
      theorem := "Section 8, Theorem 8.1 steps (e), (5)–(6) (precomputed-reciprocal modular \
        reduction)",
      locator := "SIAM J. Comput. 15(4):994–1003 (1986), author copy \
        (homes.cs.washington.edu/~beame/papers/division.pdf), §8 p. 1001" },
    { paper := NaorReingold2004,
      theorem := "Section 4.3, single fixed-modulus subset-product TC⁰ arithmetic core of \
        Theorem 4.5",
      locator := "Author PDF (gdh.pdf, omereingold.wordpress.com), §4.3, printed p. 21 \
        (PDF p. 22)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Threshold.exists_modConst_circuit,
    Cslib.Circuits.Boolean.Threshold.exists_modSubsetProd_circuit
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for ReifTate1992 (thresh.pdf, SHA-256 7790120e), \
    BeameCookHoover1986 (division.pdf, SHA-256 ea9036f7), and NaorReingold2004 (gdh.pdf, SHA-256 \
    1aacf6b5) inspected by author for locator recording; awaits independent non-author source \
    check."
  scope := "Nonuniform unweighted threshold circuits over Threshold.signature with explicit \
    polynomial gate (Circuit.size) and wire (Circuit.totalFanIn) bounds for every positive \
    modulus M (hM : 1 ≤ M). exists_modConst_circuit computes P % M on B-bit inputs in fixed depth \
    ≤ 48 via precomputed scaled reciprocal ⌈2^B / M⌉. exists_modSubsetProd_circuit computes a \
    single fixed-modulus subset product x ↦ (α₀ * ∏_{i, x i} α_i) % M in fixed depth ≤ 97, which \
    is the modular-arithmetic core invoked twice in NaorReingold2004 §4.3 Theorem 4.5. The \
    circuits are noncomputable and nonuniform with no uniformity or runtime claim; full \
    two-subset-product PRF evaluation and cryptographic security are outside this module (DDH \
    security is formalized separately in CslibFrontier/Crypto/Computational/NaorReingold/)."
