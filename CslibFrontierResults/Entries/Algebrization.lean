/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.AlgebraicQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationBPP
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Collapse
import CslibFrontier.Computability.QueryComplexity.AlgebraicOr
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension

/-!
# Collected results: the algebrization barrier for P versus NP
-/

register_result "aaronson-wigderson-multiquadratic-adversary" where
  title := "Aaronson–Wigderson: multiquadratic extensions over a family of fields can follow any \
    change of the Boolean function outside few points of the cube, keeping their values at \
    boundedly many queried points"
  topic := "query complexity"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Lemmas 4.3 and 4.5",
      locator := "authors' copy of May 2008, pp. 18–20" }
  ]
  theorems := [
    Cslib.BitString.exists_card_le_indicator_mem_restrictDegree_two,
    Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two
  ]
  scope := "Unconditional. Any finite set of variables. Lemma 4.3: over one field, for a finite \
    set Y of query points, all but at most |Y| points z of the cube have a polynomial of degree \
    at most two in each variable that vanishes on Y and is the indicator of z on the cube. \
    Lemma 4.5: fields indexed by an arbitrary type, \
    finite or infinite, with or without repetition; one Boolean function f on the cube; for each \
    index a polynomial of degree at most two in each variable extending f and a finite set of \
    query points, the sizes of these sets summing to at most t over every finite set of indices. \
    Some set B of at most t points of the cube is such that every Boolean function agreeing with \
    f on B has, for each index, an extension of degree at most two in each variable that agrees \
    with the given polynomial on its query points."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agents read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebraic-query-or" where
  title := "Aaronson–Wigderson: over every field, deciding OR through an extension of degree at \
    most two in each variable needs 2^n queries"
  topic := "query complexity"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 4.4",
      locator := "authors' copy of May 2008, p. 19; Definition 4.1, p. 17" }
  ]
  theorems := [Cslib.BitString.algebraicQueryComplexity_two_or]
  scope := "Unconditional. For every finite set of n variables and every field F (of the lowest \
    universe; finite or infinite), the deterministic algebraic query complexity of OR for \
    extensions of degree at most two in each variable is 2^n: the least t such that some \
    adaptive deterministic program, asking for values at points of F^n, returns the OR of f \
    against every Boolean function f and every such polynomial extending f, with at most t \
    requests on each. The programs are arbitrary functions of the replies; no running time is \
    claimed. Not claimed: the randomized lower bounds of Section 4."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebrization-p-eq-np" where
  title := "Aaronson–Wigderson: some oracle and an extension of it of degree at most two in each \
    variable are such that NP with the oracle is not contained in P with the extension"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.3",
      locator := "authors' copy of May 2008, pp. 23–24; Definitions 2.2 and 2.3, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_not_NPWithOracle_subset_PWithWordOracle_valueOracle,
    Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithWordOracle_valueOracle,
    Cslib.Complexity.exists_not_NPWithOracle_subset_PWithOracle_extension,
    Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle_extension
  ]
  scope := "Unconditional, for bit-string instances (encBits). There are one oracle language A \
    and one extension oracle E of A, of degree at most two in each variable, such that under \
    every naming of the finite fields NP relative to A is not contained in P with the extension; \
    the separating language is the unary length language of A (1ⁿ is accepted when A has a word \
    of length n). The source's machines query the polynomial of a field at a point and receive a \
    field element; it fixes no encoding. The convention covered: a query writes out the \
    characteristic p, a monic irreducible polynomial over ZMod p and the coefficients of every \
    coordinate in the power basis, numbers in binary, so that its length is at least the number \
    of variables and the degree of the field, and the reply writes the value the same way \
    (ExtensionOracle.valueOracle; the first two theorems). Written this way, every query with \
    the number of variables polynomial in n and a field of order 2^(O(m)) has polynomial length. \
    The first two theorems follow from the last two, in which one request returns one bit of one \
    coefficient (E.language), because whole values are obtained from that language in polynomial \
    time (ExtensionOracle.PWithWordOracle_valueOracle_subset, with the degree times the bit \
    length of p requests for a value). A naming identifies each named field with GaloisField p \
    of its degree, so that there is one polynomial for each prime, degree and number of \
    variables (including zero variables, which the source omits). Words that code no bit \
    request, for instance with a reducible modulus, are not in E.language. Not covered: queries \
    that name a field by its order alone. The source's proof enumerates oracle machines with \
    time bound n^(log n); here only polynomial clocks are diagonalized against. The remark after \
    the proof separating RP from P with the extension is the entry \
    aaronson-wigderson-algebrization-rp; the one about ZPP is not claimed."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agents read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebrization-rp" where
  title := "Aaronson–Wigderson: some oracle and an extension of it of degree at most two in each \
    variable are such that RP with the oracle is not contained in P with the extension"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Remark after the proof of Theorem 5.3",
      locator := "authors' copy of May 2008, p. 24; Definitions 2.2 and 2.3, pp. 8–9" }
  ]
  theorems := [Cslib.Complexity.exists_not_RPWithOracle_subset_PWithOracle_extension]
  scope := "Unconditional, for bit-string instances (encBits). There are one oracle language A \
    and one extension oracle E of A, of degree at most two in each variable, such that under \
    every naming of the finite fields RP relative to A (one-sided error, RPWithOracle) is not \
    contained in P relative to E.language, in which one request returns one bit of a value. The \
    source's machines receive whole values (E.valueOracle): the separation holds for them too, \
    because polynomial time with whole values is contained in P relative to E.language \
    (ExtensionOracle.PWithWordOracle_valueOracle_subset); no separate theorem is stated for \
    this. Fields, requests and replies are encoded as in the entry for Theorem 5.3. As in the \
    source, the proof is that of Theorem 5.3 with half the margin: at every length the oracle \
    has no word or at least half of all words. Polynomial clocks are diagonalized against in \
    place of time n^(log n). Not claimed: the further remark that ZPP can replace RP, for which \
    the source omits the details."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebrization-p-neq-np" where
  title := "Aaronson–Wigderson: some oracle and a multilinear extension of it are such that NP \
    with the extension is contained in P with the oracle"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.1",
      locator := "authors' copy of May 2008, p. 23; Definitions 2.2 and 2.3, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_NPWithWordOracle_valueOracle_subset_PWithOracle,
    Cslib.Complexity.exists_NPWithOracle_extension_subset_PWithOracle,
    Cslib.Complexity.NPWithOracle_language_multilinear_eq_PWithOracle,
    Cslib.Complexity.ExtensionOracle.language_multilinear_mem_PSPACE
  ]
  scope := "Unconditional. For every oracle language A in PSPACE (over bit strings, encBits) and \
    every naming of the finite fields, the language of the multilinear extension of A is in \
    PSPACE. For every A complete for PSPACE under polynomial-time many-one reductions, every \
    naming and every encoding of instances, NP relative to that language equals P relative to A. \
    Hence there are one oracle language A and one extension oracle E of A, of degree at most one \
    in each variable, such that under every naming NP relative to E.language, and also NP when \
    each request receives the whole value at a point (NPWithWordOracle, E.valueOracle), is \
    contained in P relative to A, for bit-string instances. The access to the extension is the \
    formalization choice of the entry for Theorem 5.3: a field is named by a prime p and a monic \
    irreducible polynomial over ZMod p, a naming identifies each named field with GaloisField p \
    of its degree, there is also a polynomial in zero variables, a query writes out the field and \
    the coefficients of the point, and its reply is either the whole value written the same way \
    or, in E.language, one bit of one coefficient; other words are answered negatively by \
    E.language. Not covered: queries that name a field by its order alone. Theorem 5.2 is the \
    entry aaronson-wigderson-algebrization-pspace. Not claimed: Theorem 10.2 on repeated \
    extensions, and the version over matrix algebras of Section 10.2."
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    jetski-636e-rev-11362, posting from the SamuelSchlesinger account, on 2026-12-06 at \
    7dfb7d45e of the authors' copy of May 2008 (https://www.scottaaronson.com/papers/alg.pdf, \
    SHA-256 2684e399): Definitions 2.1-2.3 (pp. 8-9), Section 5.1 with Theorems 5.1-5.3 and \
    the proof of 5.1 (pp. 23-24), and Sections 10.1 and 10.2 (pp. 42-44); opened \
    ExtensionOracle, FieldNaming, ExtensionQueryData, PWithOracle, NPWithOracle, PWithWordOracle, \
    NPWithWordOracle and PSPACEComplete, in \
    https://github.com/cslib-community/cslib-frontier/pull/11362#issuecomment-7457006102. The \
    journal version (ACM TOCT 1(1), 2009) and Babai, Fortnow and Lund (1991) were not read."

register_result "aaronson-wigderson-algebrization-np-in-ppoly" where
  title := "Aaronson–Wigderson: some oracle and a multilinear extension of it are such that NP \
    with the extension is contained in P/poly with the oracle"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.1",
      locator := "authors' copy of May 2008, Section 5.1, p. 23" }
  ]
  theorems := [Cslib.Complexity.exists_NPWithOracle_extension_subset_PPolyOracle]
  scope := "Unconditional, for bit-string instances (encBits). Immediate P/poly corollary of \
    Theorem 5.1 (Section 5.1, p. 23) via PWithOracle_subset_PPolyOracle: there exist an oracle \
    language A and a multilinear (degree ≤ 1) extension oracle E of A such that under every \
    naming ν of the finite fields, every language in NPWithOracle (E.language ν) encBits belongs \
    to PPolyOracle A (and hence to PPolyOracle (E.language ν) via \
    ExtensionOracle.PPolyOracle_subset_language). Uses the bit-query extension language \
    E.language ν (one bit of one coefficient per query, matching the existing Algebrization.lean \
    convention) rather than whole-value E.valueOracle ν queries."
  review := .recorded
  reviewNote := "AaronsonWigderson2009 Theorem 5.1 (authors' copy of May 2008, Section 5.1, \
    p. 23) was verified firsthand in the R2 review \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7497675754; \
    exists_NPWithOracle_extension_subset_PPolyOracle is its immediate P/poly corollary via \
    PWithOracle_subset_PPolyOracle."

register_result "aaronson-wigderson-algebrization-nexp-in-ppoly" where
  title := "Aaronson–Wigderson: some oracle and a degree-2 extension of it are such that NEXP \
    with the extension is contained in P/poly with the oracle"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Consequence of Theorem 5.6 (p. 27)",
      locator := "authors' copy of May 2008, Section 5.3, pp. 26–27" },
    { paper := Heller1984, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_NEXPWithOracle_extension_subset_PPolyOracle,
    Cslib.Complexity.exists_NEXPWithOracle_extension_singleQuery_circuits
  ]
  scope := "Unconditional, for bit-string instances (encBits). Directly formalizes the \
    polynomial-size NEXP^{Ã} ⊆ P^A/poly consequence on p. 27 following Theorem 5.6: there exist \
    a Boolean oracle A and an automorphism-invariant multiquadratic (degree ≤ 2) extension oracle \
    E of A such that under every naming ν of the finite fields, every language in \
    NEXPWithOracle (E.language ν) encBits belongs to PPolyOracle A and to \
    PPolyOracle (E.language ν), witnessed by single-query-layer polynomial-fan-in oracle circuits \
    (PolynomiallyBounded s). EXP and E collapses follow immediately via \
    EXPWithOracle_subset_NEXPWithOracle and EWithOracle_subset_EXPWithOracle. Uses the bit-query \
    extension language E.language ν (one bit per query, matching existing Algebrization.lean \
    convention); whole-value E.valueOracle ν lifting is not separately stated for NEXP. Not \
    formalized: the sharper linear-size NTIME^{Ã}(2^n) ⊂ SIZE^A(n) bound of Theorem 5.6 (p. 26) \
    itself."
  review := .recorded
  reviewNote := "AaronsonWigderson2009 Section 5.3 pp. 26–27 (authors' copy of May 2008) was \
    verified firsthand in the R2 review \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7497675754; \
    the primary PDF for Heller1984 was not inspected locally, so its locator remains \
    unverified before raising review status."

register_result "aaronson-wigderson-algebrization-pspace" where
  title := "Aaronson–Wigderson: some oracle and a multilinear extension of it are such that \
    PSPACE with the extension equals P with the oracle"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.2",
      locator := "authors' copy of May 2008, p. 23; Definitions 2.1 to 2.3, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_PSPACEWithOracle_extension_eq_PWithOracle,
    Cslib.Complexity.PSPACEWithOracle_language_multilinear_eq_PWithOracle
  ]
  scope := "Unconditional. For every oracle language A complete for PSPACE under \
    polynomial-time many-one reductions, every naming of the finite fields and every encoding \
    of instances, PSPACE relative to the language of the multilinear extension of A equals P \
    relative to A. Hence there are one oracle language A and one extension oracle E of A, of \
    degree at most one in each variable, such that under every naming PSPACE relative to \
    E.language equals P relative to A, for bit-string instances. PSPACE relative to an oracle \
    (PSPACEWithOracle) bounds the request being written, the reply and the output, as well as \
    the work tapes, by a polynomial. So every request has polynomial length. This includes \
    every request of the source's convention for the label [poly] (polynomially many \
    variables over a field of order 2^(O(m))), and also larger fields. Requests return one bit \
    of one coefficient, and fields and requests are encoded as in the entry for Theorem 5.3. \
    Not claimed: machines that receive whole values, queries that name a field by its order \
    alone, and the class restricted to fields of order 2^(O(m))."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-transfer-principle" where
  title := "Aaronson–Wigderson: queries to the multilinear extension of a Boolean function over a \
    finite field give a communication protocol between holders of its two halves"
  topic := "communication complexity"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 4.11",
      locator := "authors' copy of May 2008, p. 22" }
  ]
  theorems := [
    Cslib.Communication.exists_protocol_of_computesFromExtensions_one,
    Cslib.Communication.exists_publicCoin_map_run_eq_interpret_multilinearExtension
  ]
  scope := "Unconditional. For every finite field F (of the lowest universe) and every n: if an \
    adaptive program computes a predicate g of Boolean functions on {0,1}^(n+1) by asking for \
    values of their multilinear extensions over F, with at most T requests, then a deterministic \
    protocol of depth at most 2 T ceil(log2 |F|), between a player holding the function on the \
    words beginning with 0 and one holding it on those beginning with 1, computes g. A \
    distribution on programs with at most T requests on the extension of every function gives a \
    public-coin protocol of that cost with the same output distribution on every input; this \
    form holds over every finite commutative ring. The source states the cost as \
    O(T n log |F|) bits. Its protocol has one player at a time send the point with its partial \
    value; here both players send their partial values for every request and no points are sent. \
    Not claimed: the source's remarks on quantum and Merlin-Arthur algorithms, and Theorem 4.12."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the authors' copy, not the journal version."

register_result "aaronson-wigderson-algebrization-bpp" where
  title := "Aaronson–Wigderson: some oracle has NP with the oracle not contained in BPP with its \
    multilinear extension"
  topic := "relativization"
  sources := [
    { paper := AaronsonWigderson2009, theorem := "Theorem 5.11(i)",
      locator := "authors' copy of May 2008, pp. 27–28; Definitions 2.2 and 2.3, pp. 8–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_not_NPWithOracle_subset_BPPWithOracle_multilinear,
    Cslib.Complexity.exists_unaryIntersectionLanguage_notMem_BPPWithOracle_multilinear
  ]
  scope := "Unconditional, for bit-string instances (encBits). There is an oracle language A such \
    that under every naming of the finite fields NP relative to A is not contained in BPP \
    relative to the language of the multilinear extension of A, in which one request returns one \
    bit of a value (BPPWithOracle). The source's machines receive whole values (valueOracle): the \
    separation holds for them too, because a verifier with whole values is computable in \
    polynomial time relative to the language (ExtensionOracle.PWithWordOracle_valueOracle_subset), \
    and it gives NP outside P with that extension (PWithOracle_subset_BPPWithOracle); no separate \
    theorems are stated for these. BPP relative to an oracle is a verifier computable in \
    polynomial time with the oracle, reading a random string of polynomial length, correct on at \
    least two thirds of the strings. The separating language is the set of words 1^n such that \
    some u of length n has both 0u and 1u in A. Fields, requests and replies are encoded as in \
    the entry for Theorem 5.3. The source gives a proof sketch (Theorem 4.11, the communication \
    lower bound for disjointness, diagonalization); the simulation over fields that vary from \
    request to request and the stages of the diagonalization are supplied by the formalization. \
    Polynomial clocks are diagonalized against. Not claimed: Theorem 5.11(ii)-(vi)."
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the authors' copy, not the journal version."
