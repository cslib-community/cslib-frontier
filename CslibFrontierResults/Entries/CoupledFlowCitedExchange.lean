/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Boundary
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedFamily
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedInterfaces
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Collapse
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Cosets
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Family
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fixed
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.PersistentFamily

/-! # Collected results: cooperating certificates and cited Res(⊕) clauses -/

register_result "coupled-flow-combined-exchange" where
  title := "Clause exchange with CP, PCR and depth-four GF(2) certificates on one trace CNF"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined.simultaneous]
  review := .recorded
  scope := "On the switched-index trace CNF with address length b = 1000 ⌈log₂ N⌉, each \
    published clause may be certified by PCR over any field, a binary triangle DAG, or a semantic \
    depth-four refutation over GF(2) whose factors have degree at most w. One cubic unsatisfiable \
    cover of semantic CG rank at most 2 with N ≥ N₀ columns serves every w ≥ 1 with \
    2w + 1 ≤ b: its trace CNF has a refutation, and every refutation of size s has \
    4s ≥ exp(N / (2 (2w + 1) (3 scale(w) 10⁹ (log₂ N + 2))^(w + 1)))."

register_result "coupled-flow-combined-fixed-degree" where
  title := "Clause exchange with CP, PCR and depth-four GF(2) certificates at a fixed degree"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined.fixed_degree]
  review := .recorded
  scope := "For each fixed w ≥ 1, the bound of coupled-flow-combined-exchange holds on arbitrarily \
    large instances, stated in the number L of propositional variables of the trace CNF: \
    N^1001 ≤ L ≤ 5 N (2N)^1000."

register_result "coupled-flow-persistent-exchange" where
  title := "Persistent parity and clause exchange on one trace CNF"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent.simultaneous,
    Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent.fixed_degree
  ]
  review := .recorded
  scope := "As coupled-flow-combined-exchange, but players may also publish parity equations, and \
    every later certificate may use all parity facts in force as a semantic domain. The same \
    bound holds for every w ≥ 1 with 2w + 1 < b on one family, and for each fixed w on \
    arbitrarily large instances."

register_result "coupled-flow-affine-bank" where
  title := "Persistent affine banks: low-rank Res(⊕) publications against dense ones"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank.simultaneous,
    Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank.width_comparison
  ]
  review := .recorded
  scope := "The persistent game may also publish disjunctions of GF(2) linear equations when a \
    policy allows them. Under the policy that keeps a reserve of 24 ⌈log₂ N⌉ effective address \
    bits per column, the bound of coupled-flow-combined-exchange holds for every w ≥ 1 with \
    2w + 1 within the reserve. On one trace CNF, disjunctions of at most 960 ⌈log₂ N⌉ equations \
    leave the bound in force, dense disjunctions of at most 3000 ⌈log₂ N⌉ + 7 equations give a \
    refutation of size 6 |φ| + 3, and with every message allowed there is one of size 3 |φ| + 3."

register_result "coupled-flow-affine-bank-upper" where
  title := "Polynomial upper bound with dense Res(⊕) publications"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank.polynomial_upper]
  review := .recorded
  scope := "For every cubic instance without a cover and every address length b, publishing \
    dense disjunctions of at most 3 (b + 2) + 1 GF(2) linear equations refutes the trace CNF with \
    size at most 384 L^3 + 3, where L is the number of its propositional variables."

register_result "coupled-flow-cited-comparison" where
  title := "Cited Res(⊕) exchange against free copies on one trace CNF"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited.comparison]
  review := .recorded
  scope := "Same formula and same allowed messages, different citation rules. For each w ≥ 1 and \
    N₀ there are a cubic instance with N ≥ N₀ columns and a number t of exceptional blocks with \
    3 ≤ t, 4t ≤ N and N ≤ t scale(w) 10⁹ (log₂ N + 2): the game that copies messages freely \
    refutes the trace CNF φ with size 3 |φ| + 3, while every refutation in which each message is \
    cited individually has size s with 4s ≥ exp of the exponent of \
    coupled-flow-combined-exchange."

register_result "coupled-flow-cited-res-xor" where
  title := "Semantic Res(⊕) lines over cited linear clauses"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited.of_cited_xor]
  review := .recorded
  scope := "For each w ≥ 1, in the cited game, a semantic refutation whose lines are linear \
    clauses over GF(2) and whose premises are admissible inputs, earlier linear clauses \
    included, gives a certificate of cost at most its number of lines. No expansion into an \
    ordinary CNF is needed."

register_result "linear-rank-free-block" where
  title := "One of r + 1 disjoint blocks stays free below a linear map of rank r"
  topic := "combinatorics"
  original := true
  sources := []
  theorems := [Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank.free_table]
  review := .recorded
  scope := "Let M be a linear map on functions β → GF(2) whose range has dimension at most r, and \
    let r + 1 injective maps A_i : α → β between finite types have pairwise disjoint images. Then \
    for some i, every Boolean function y on α extends along A_i to a Boolean function B(y) on β, \
    with B(y)(A_i x) = y(x), whose bits have the same image under M as the bits of a fixed \
    Boolean function on β."
