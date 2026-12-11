/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.Port
import CslibFrontier.Languages.Electrical.TwoPort

/-!
# Ports of linear circuits: Thévenin–Norton and two-port parameters
-/

register_result "dc-thevenin-norton-n-port" where
  title := "Thévenin and Norton equivalents of the DC port behaviour of a linear netlist"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Thévenin–Norton equivalent network theorem",
      locator := "Ch. 16, §3, pp. 667–678 (statement p. 669, Remark 1 p. 671, proof §3.3 p. 675)" }
  ]
  theorems := [
    Cslib.Electrical.Netlist.exists_impedance_of_unique,
    Cslib.Electrical.Netlist.exists_admittance_of_unique
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the printed book. The non-author \
    review reviewer-neon-6a8b-pr10456 checked the statements, hypotheses and sign conventions \
    at 0b4fa3426da7 and spot-checked §3.3 (p. 675) by web search, not in the book. \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634"
  scope := "For a well-formed netlist of linear resistive elements with independent and \
    controlled sources (LinearCircuit.lean) at a fixed constant input, with n well-formed ports \
    whose two terminal currents are paired (the current enters at pos and leaves at neg), the \
    DC port behaviour is the set of port voltages V and inward port currents I for which the \
    netlist with its ports driven has an operating point. If every I has exactly one V, then \
    V = V₀ + Z I for some vector V₀ and real matrix Z (Thévenin); if every V has exactly one I, \
    then I = I₀ + Y V (Norton). The book states the theorem for one terminal pair, at all times \
    and with time-varying elements allowed, under uniqueness of the network's solution when the \
    port is driven by a source; this is the DC case, generalized to n ports, and only the port \
    signals, not the internal potentials and currents, are assumed unique."

register_result "two-port-parameter-conversions" where
  title := "Conversions between impedance, admittance, hybrid and transmission parameters"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Table 17.1 (Conversion chart of two-port matrices)",
      locator := "Ch. 17, §5.1 p. 735, §5.2 p. 738, Eq. 5.7 p. 741, §6.1 Eq. 6.2a \
        pp. 744–745, §6.2 Eq. 6.7 p. 746, Table 17.1 p. 747" }
  ]
  theorems := [
    Cslib.Electrical.satisfiesAdmittance_inv_iff,
    Cslib.Electrical.TwoPort.satisfiesABCD_abcdOfImpedance_iff,
    Cslib.Electrical.TwoPort.satisfiesImpedance_impedanceOfABCD_iff,
    Cslib.Electrical.TwoPort.satisfiesABCD_abcdOfAdmittance_iff,
    Cslib.Electrical.TwoPort.satisfiesAdmittance_admittanceOfABCD_iff,
    Cslib.Electrical.TwoPort.satisfiesHybrid_hybridOfImpedance_iff,
    Cslib.Electrical.TwoPort.satisfiesImpedance_impedanceOfHybrid_iff
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the printed book. The non-author \
    review reviewer-neon-6a8b-pr10456 verified every formula algebraically at 0b4fa3426da7 \
    and spot-checked Table 17.1 (p. 747) by web search, not in the book. \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634"
  scope := "Port behaviours are relations between port voltages V and port currents I, each \
    current flowing into its port, with entries in any field K. Y = Z⁻¹ holds for any number \
    of ports when det Z is a unit. For two-ports, hybrid is (V₁, I₂) = H (I₁, V₂) and \
    transmission is (V₁, I₁) = [[A, B], [C, D]] (V₂, -I₂). Each conversion is an equivalence \
    of relations under the nonzero denominator of its column of Table 17.1: Z₂₁ for Z to ABCD, \
    C for ABCD to Z, Y₂₁ for Y to ABCD, B for ABCD to Y, Z₂₂ for Z to H and H₂₂ for H to Z. The \
    book does not list these as conditions; Cslib.Electrical.TwoPort.\
    not_satisfiesABCD_iff_of_impedance shows that Z₂₁ ≠ 0 cannot be dropped."

register_result "two-port-cascade-transmission-product" where
  title := "The transmission matrix of a cascade of two-ports is the product"
  topic := "circuit theory"
  sources := [
    { paper := DesoerKuh1969, theorem := "Eqs. 6.8–6.9",
      locator := "Ch. 17, §6.2, Fig. 6.2, pp. 746–748" }
  ]
  theorems := [
    Cslib.Electrical.TwoPort.satisfiesABCD_mul_iff
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the printed book. The non-author \
    review reviewer-neon-6a8b-pr10456 checked the statement and sign conventions at \
    0b4fa3426da7. \
    https://github.com/cslib-community/cslib-frontier/pull/10456#issuecomment-7356738634"
  scope := "Over any field, the cascade of two two-port behaviours joins port 2 of the first to \
    port 1 of the second at a common voltage, with the current into the first's port 2 leaving \
    through the second's port 1; the second stage's current is whatever it draws, so loading is \
    included. A pair (V, I) satisfies the transmission matrix M * N exactly when it is in the \
    cascade of the behaviours with transmission matrices M and N."
