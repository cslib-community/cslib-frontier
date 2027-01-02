/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Spectrum

/-!
# Collected results: the spectrum theorem
-/

register_result "spectrum-theorem" where
  title := "Jones–Selman and Fagin: the spectra of first-order sentences are the sets of positive \
    integers in NE"
  topic := "descriptive complexity"
  sources := [
    { paper := Fagin1974,
      theorem := "Theorem 6(2), and display (3) on closure under complement",
      locator := "SIAM-AMS Proceedings 7 (1974), printed pp. 53, 58 and 59 (NP₁ is defined on \
        p. 51)" },
    { paper := JonesSelman1974, theorem := unverified, locator := unverified },
    { paper := DurandJonesMakowskyMore2009,
      theorem := "Theorem 5.5 and Corollary 5.6",
      locator := "arXiv:0907.5495v1, p. 29" }
  ]
  theorems := [
    Cslib.Logic.FO.isFOSpectrum_iff_mem_NE,
    Cslib.Logic.FO.forall_isFOSpectrum_compl_iff
  ]
  review := .recorded
  reviewNote := "No independent source check yet. On the authoring side, an AI agent read \
    Fagin1974 in an archived copy of the author's scan \
    (http://www.almaden.ibm.com/cs/people/fagin/genspec.pdf, Internet Archive capture \
    20030427132305, SHA-256 09c75921082f66c2; printed page = PDF page + 42). JonesSelman1974 is \
    cited for credit: only its abstract was read, and its theorem numbers were not checked."
  scope := "A set S of natural numbers is the spectrum of a first-order sentence over some finite \
    relational vocabulary iff every element of S is positive and S is in NE encNat, where encNat \
    writes a number in binary with the least significant digit first and NE is the union of the \
    classes NTIME(2^(k n)). Spectra are sets of positive integers; {0} is in NE encNat and is not \
    a spectrum. Deviations from Fagin1974: relational vocabularies only (the paper allows \
    function symbols); relation symbols may have arity 0; least significant digit first (the \
    paper writes the most significant digit first); NTIME bounds all computation paths, which \
    halt or get stuck within the bound (the paper bounds an accepting computation on each \
    accepted word); NTIME allows constant factors (the paper has the exact bound 2^(k l) with k \
    positive); the machines have a binary work alphabet and are constrained only on codes of \
    numbers (the paper allows any finite tape alphabet and requires every other word to be \
    rejected). None of them changes the class of spectra or NE, but these equivalences are not \
    stated in Lean. The second theorem says that spectra are closed under complement in the \
    positive integers iff NE encBits is closed under complement. It decides neither side: the \
    left side is Asser's problem, which DurandJonesMakowskyMore2009 lists as open (Open Question \
    2, p. 7). The corresponding statement of display (3) for generalized spectra and NP is not \
    registered here."
