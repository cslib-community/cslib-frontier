/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedAddition
import CslibFrontier.Computability.Circuit.Boolean.TC0.IteratedProduct

/-!
# Collected results: nonuniform `TC⁰` circuits for iterated addition and multiplication
-/

register_result "tc0-iterated-addition" where
  title := "Nonuniform TC⁰ circuits for iterated integer addition"
  topic := "circuit complexity"
  sources := [
    { paper := Immerman1999,
      theorem := "Exercise 5.29(1) (with Definition 5.17)",
      locator := "Chapter 5, pp. 111–112 and pp. 105–106 \
        (author ch5.pdf PDF pp. 23–24 and 17–18)" },
    { paper := HesseAllenderBarrington2002,
      theorem := "Section 2.1 (nonuniform TC⁰) and Section 2.2 (iterated addition in TC⁰)",
      locator := "J. Comput. Syst. Sci. 65(4), 2002, pp. 695–716; author division.pdf, \
        preprint pp. 4–5" },
    { paper := ChandraStockmeyerVishkin1984, theorem := unverified, locator := unverified },
    { paper := Vollmer1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.TC0.val_eval_iteratedAddCircuit,
    Cslib.Circuits.Boolean.TC0.depth_iteratedAddCircuit_le,
    Cslib.Circuits.Boolean.TC0.size_iteratedAddCircuit_le,
    Cslib.Circuits.Boolean.TC0.fanInAtMost_iteratedAddCircuit,
    Cslib.Circuits.Boolean.TC0.iteratedAdd_bit_mem_TC0
  ]
  scope := "Cslib.Circuits.Boolean.TC0 is nonuniform TC⁰ (ConstDepth Threshold.interpretation = \
    ConstDepth (Unbounded.extInterpretation majority)), without first-order, logspace, or \
    polynomial-time uniformity (unlike Immerman1999 Definition 5.17's FO-uniform ThC⁰ and \
    HesseAllenderBarrington2002's DLOGTIME-uniform TC⁰). iteratedAddCircuit m L is a \
    noncomputable nonuniform circuit family (using classical Fintype.equivFinOfCardEq in \
    weightedSumGe) of constant depth ≤ 10 and explicit polynomial gate count and FanInAtMost \
    bounds (strengthening bare gate-count TC0), computing all iterAddOutW m L output bits \
    simultaneously for the exact unsigned sum (LSB-first via BitString.equivFin) of m variable \
    L-bit integers packed row-major via finProdFinEquiv (including m = 0 and L = 0). \
    iteratedAdd_bit_mem_TC0 witnesses nonuniform TC0 slice-language membership for any schedule \
    m n * L n ≤ n and fixed per-length output bit index j : ℕ → ℕ. Immerman1999 Chapter 5 \
    (whose Exercise 5.29(1) hint on p. 112 gives the even/odd log n-block split) and \
    HesseAllenderBarrington2002 were checked firsthand in their open author PDFs; primary full \
    texts of ChandraStockmeyerVishkin1984 and Vollmer1999 were not inspected directly."

register_result "tc0-iterated-multiplication" where
  title := "Nonuniform TC⁰ circuits for iterated integer multiplication"
  topic := "circuit complexity"
  sources := [
    { paper := BeameCookHoover1986,
      theorem := "Theorem 5.3 (using the CRT and discrete-log pipeline of Section 4 Lemma 4.1, \
        Theorem 4.2 and Section 5 Lemma 5.1; nonuniform TC⁰ realization)",
      locator := "SIAM J. Comput. 15(4), 1986, pp. 996–999 (author division.pdf, PDF pp. 3–6)" },
    { paper := ImmermanLandau1995,
      theorem := "Theorem 2.3 (with Definitions 2.1 and 2.5)",
      locator := "Information and Computation 116(1), 1995, pp. 103–116; author mult.pdf, \
        Section 2, preprint pp. 2–3" },
    { paper := HesseAllenderBarrington2002,
      theorem := "Section 1, Section 2 (Imult), Section 2.1 (nonuniform TC⁰), and Section 3",
      locator := "J. Comput. Syst. Sci. 65(4), 2002, pp. 695–716; author division.pdf, \
        preprint pp. 2, 4–5, 7" },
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
    without P-uniformity (BeameCookHoover1986 Theorem 5.3; ImmermanLandau1995 Theorem 2.3) or \
    DLOGTIME-uniformity / FOM and integer division (HesseAllenderBarrington2002 Corollary 6.3, \
    which remains open). BeameCookHoover1986 states its CRT + discrete-logarithm + \
    hardwired-primes construction (Theorem 5.3) for P-uniform NC¹; Reif (recorded in \
    ImmermanLandau1995 Theorem 2.3 and HesseAllenderBarrington2002 §§1, 3, with the CRR and \
    discrete-logarithm pipeline reviewed in §4) observed the same pipeline runs in \
    constant-depth threshold circuits. iteratedProdCircuit m L is a \
    noncomputable nonuniform circuit family (classical choices for Fintype.equivFinOfCardEq, \
    primitive roots of (ZMod p)ˣ, discrete logs, and CRT orthogonal idempotents) of constant \
    depth ≤ 28 and explicit polynomial gate count and FanInAtMost bounds (strengthening bare \
    gate-count TC0), computing all m * L + 1 output bits simultaneously for the exact unsigned \
    product (LSB-first via BitString.equivFin) of m variable L-bit integers packed row-major via \
    finProdFinEquiv (including m = 0, L = 0, and zero factors). iteratedProd_bit_mem_TC0 \
    witnesses nonuniform TC0 slice-language membership for any schedule m n * L n ≤ n and fixed \
    per-length output bit index j : ℕ → ℕ (whereas ImmermanLandau1995 Definition 2.5 and \
    HesseAllenderBarrington2002 §2 encode the bit index as part of the input; the multi-output \
    circuit computes all bits simultaneously). BeameCookHoover1986, ImmermanLandau1995, and \
    HesseAllenderBarrington2002 were checked firsthand in their open author PDFs; Vollmer1999 \
    was not inspected directly."
