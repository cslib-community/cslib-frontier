/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedProduct

/-!
# Collected results: nonuniform `TC⁰` circuits for iterated multiplication

The nonuniform iterated-addition theorems of `TC0/IteratedAddition.lean` are not registered: their
cited sources (Immerman 1999, Exercise 5.29(1); Hesse–Allender–Barrington 2002, §2.2) state
uniform results, which remain open (#10992).
-/

register_result "tc0-iterated-multiplication" where
  title := "Nonuniform TC⁰ circuits for iterated integer multiplication"
  topic := "circuit complexity"
  sources := [
    { paper := HesseAllenderBarrington2002,
      theorem := "Section 1 (Reif's observation that iterated multiplication is in TC⁰), with \
        Section 2 (Imult) and Section 2.1 (nonuniform TC⁰)",
      locator := "J. Comput. Syst. Sci. 65(4), 2002, pp. 695–716; author division.pdf, \
        preprint pp. 2, 4–5" },
    { paper := Vollmer1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.TC0.val_eval_iteratedProdCircuit,
    Cslib.Circuits.Boolean.TC0.depth_iteratedProdCircuit_le,
    Cslib.Circuits.Boolean.TC0.size_iteratedProdCircuit_le,
    Cslib.Circuits.Boolean.TC0.fanInAtMost_iteratedProdCircuit,
    Cslib.Circuits.Boolean.TC0.iteratedProd_bit_mem_TC0
  ]
  scope := "Cslib.Circuits.Boolean.TC0 is nonuniform TC⁰ (ConstDepth Threshold.interpretation), \
    as defined in HesseAllenderBarrington2002 Section 2.1; the cited source statement is HAB \
    Section 1 (p. 2), which places iterated multiplication in TC⁰ before uniformity is raised. \
    The stronger uniform results are not stated here and remain open (#10992): P-uniform ThC⁰ \
    (ImmermanLandau1995 Theorem 2.3, attributed to Reif), P-uniform depth-O(log n) fan-in-two \
    circuits (BeameCookHoover1986 Theorem 5.3, i.e. NC¹), and DLOGTIME-uniform TC⁰ = FOM with \
    integer division (HesseAllenderBarrington2002 Corollary 6.3). The circuit follows the CRT, \
    discrete-logarithm and hardwired-primes construction of BeameCookHoover1986 Sections 4–5 \
    (Lemma 4.1, Theorem 4.2, Lemma 5.1), run in constant-depth threshold circuits as Reif \
    observed (HAB Section 1; the pipeline is reviewed in HAB Section 4). iteratedProdCircuit m L \
    is a noncomputable nonuniform circuit family (classical choices for \
    Fintype.equivFinOfCardEq, primitive roots of (ZMod p)ˣ, discrete logs, and CRT orthogonal \
    idempotents) of constant depth ≤ 28 and explicit polynomial gate count and FanInAtMost \
    bounds (strengthening bare gate-count TC0), computing all m * L + 1 output bits \
    simultaneously for the exact unsigned product (LSB-first via BitString.equivFin) of m \
    variable L-bit integers packed row-major via finProdFinEquiv (including m = 0, L = 0, and \
    zero factors). iteratedProd_bit_mem_TC0 witnesses nonuniform TC0 slice-language membership \
    for any schedule m n * L n ≤ n and fixed per-length output bit index j : ℕ → ℕ (whereas \
    HesseAllenderBarrington2002 §2 encodes the bit index as part of the Imult input; the \
    multi-output circuit computes all bits simultaneously). HesseAllenderBarrington2002 was \
    checked firsthand in its open author preprint; Vollmer1999 was not inspected directly."
