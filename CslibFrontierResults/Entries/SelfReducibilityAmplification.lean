/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification

/-!
# Collected results: Allender–Koucký self-reducibility amplification
-/

register_result "allender-koucky-self-reducibility-amplification" where
  title := "Allender–Koucký: upper-bound compression and lower-bound amplification from strong \
    downward self-reducibility"
  topic := "circuit complexity"
  sources := [
    { paper := AllenderKoucky2010,
      theorem := unverified,
      locator := "ECCC TR08-038 Revision 2, Section 2.1, pp. 4–5 (amplification theorem and \
        corollary numbers not yet verified against the primary PDF)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le,
    Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le,
    Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible,
    Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible
  ]
  corollaries := [
    Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound,
    Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le
  ]
  scope := "Unconditional and nonuniform. Over any Boolean basis extending unbounded-fan-in \
    De Morgan gates, if a language A is strongly downward self-reducible with size envelope s \
    (eventually for every small ε > 0, pure De Morgan oracle circuits of depth O(1/ε), gate and \
    wire count O(s n), and oracle queries of arity at most ⌊n^ε⌋₊) and lies in ConstDepthWires I \
    (respectively ConstDepth I), then for every ε > 0 there exist constants d and c such that \
    eventually A.slice n has depth-d circuits of gate and wire count (respectively gate count) at \
    most c · s n · n^ε. The same compression holds for bounded-depth threshold-oracle downward \
    self-reductions (Threshold.DownwardSelfReducible) against TC0Wires and TC0. Note that TC0 in \
    CslibFrontier/Computability/Circuit/Boolean/TC0.lean bounds only gate count and allows \
    unbounded gate fan-in and wire multiplicity (LT⁰), whereas TC0Wires bounds total wire count \
    polynomially (Circuit.totalFanIn), matching Allender–Koucký's wire measure for TC⁰. By \
    contraposition, a single depth-independent Ω(n^(1+ε)) lower bound holding infinitely often \
    rules out membership in TC0 (gates), TC0Wires (wires), or ACC0 (wires). Instantiating at \
    parity yields unconditional depth-d threshold circuits of at most c · n^(1+ε) gates and wires \
    for all n ≥ 1. Not covered: Dlogtime uniformity and the MAJ downward self-reduction."

register_result "allender-koucky-word-problem-amplification" where
  title := "Allender–Koucký: strong downward self-reducibility of finite-group word problems and \
    TC⁰ / ACC⁰ vs. NC¹ separation bridges"
  topic := "circuit complexity"
  sources := [
    { paper := AllenderKoucky2010,
      theorem := "Proposition 7 (monoid/group word problem self-reduction); separation corollary \
        number unverified",
      locator := "ECCC TR08-038 Revision 2, Section 2.2, p. 7; Proposition 7, p. 11" },
    { paper := Barrington1989,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage,
    Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.TC0_ne_NC_one_of_s5WordLanguage_size_lower_bound,
    Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound
  ]
  corollaries := [
    Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one,
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity,
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage,
    Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one,
    Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0
  ]
  scope := "Unconditional and nonuniform. For every finite group G and injective k-bit block \
    encoding enc : G ↪ BitString k (k ≥ 1), the identity word language groupWordLanguage enc \
    lies in NC 1 and satisfies StronglyDownwardSelfReducible (groupWordLanguage enc) id (using \
    groupWordLanguage enc itself as oracle via iterated O(√n)-query reduction, rather than \
    Proposition 7's multi-bit product oracle). Boundary conventions of groupWordLanguage enc: \
    k-bit blocks outside Set.range enc decode to 1 : G, trailing n % k bits are ignored, and \
    inputs of length n < k have empty block product 1 (hence are accepted). Instantiating at \
    Equiv.Perm (Fin 5) with the 15-bit encoding encPermFive gives s5WordLanguage ∈ NC 1 \\ AC0, \
    so any single depth-independent Ω(n^(1+ε)) lower bound holding infinitely often on \
    s5WordLanguage separates TC0Wires ⊂ NC 1 (wire count), ACC0 ⊂ NC 1 (wire count), and \
    TC0 ≠ NC 1 (gate count; TC0 on main allows unbounded fan-in/wire multiplicity, so TC0 ⊆ NC 1 \
    is not assumed). Not covered: Dlogtime uniformity and exact theorem/corollary numbering for \
    Section 4 of ECCC TR08-038 Revision 2."
