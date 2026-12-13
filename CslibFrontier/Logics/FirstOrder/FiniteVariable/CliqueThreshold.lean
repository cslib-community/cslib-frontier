/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold.FoModTwo
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold.ZqCfi

/-!
# `C^{k-1}_{∞ω}` clique lower bound and unordered `FO + MOD_2` `#K_k mod 2` undefinability

Umbrella module re-exporting two classical finite-model-theory undefinability lower bounds for
`k`-cliques and `k`-clique counts on unordered finite simple graphs (`k ≥ 2`):

* **`CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold.ZqCfi`**: compact undirected
  `ℤ_q`-CFI graphs over `K_k` (`ZqCfiVert`, `zqCfiGraph`), exact `k`-clique counts
  (`card_cliqueFinset_zqCfiGraph_zero`, `card_cliqueFinset_zqCfiGraph_eq_zero`), Duplicator's win
  in the infinite `(k - 1)`-pebble bijective game (`bijPebbleWinsForever_zqCfiGraph`), and the
  one-sided `(k - 1)`-variable `C^{k-1}_{∞ω}` lower bound for `Clique_k` and `#K_k % m`
  (`exists_infinitaryCounting_equiv_cliqueCount_mod`).
* **`CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold.FoModTwo`**: the unary parity
  quantifier `ModTwoQuant` and its extensional `Quantifier` instances, together with unordered
  `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`) at any variable
  count (`exists_foModTwo_equiv_odd_even_cliqueCount`).

## Main definitions

* `Cslib.Logic.FO.FiniteVariable.ZqCfiVert`: vertex type of the compact `ℤ_q`-CFI graph over `K_k`.
* `Cslib.Logic.FO.FiniteVariable.zqCfiGraph`: undirected `ℤ_q`-CFI simple graph over `K_k`.
* `Cslib.Logic.FO.FiniteVariable.ModTwoQuant`: quantifier tags (`∃` and unary `MOD_2`) for
  `FO + MOD_2`.
* `Cslib.Logic.FO.FiniteVariable.instExQuantTagModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instQuantifierModTwoQuant`,
  `Cslib.Logic.FO.FiniteVariable.instLawfulExQuantModTwoQuant`: extensional semantics of
  `ModTwoQuant` on arbitrary domains.

## Main results

* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_zero`: exact `k`-clique count
  `q ^ (k - 1).choose 2` of `zqCfiGraph k q 0`.
* `Cslib.Logic.FO.FiniteVariable.card_cliqueFinset_zqCfiGraph_eq_zero`: `zqCfiGraph k q f` is
  `K_k`-free whenever `∑ u, f u ≠ 0`.
* `Cslib.Logic.FO.FiniteVariable.bijPebbleWinsForever_zqCfiGraph`: Duplicator wins the infinite
  `(k - 1)`-pebble bijective game between `zqCfiGraph k q 0` and
  `zqCfiGraph k q (Pi.single u₀ 1)`.
* `Cslib.Logic.FO.FiniteVariable.exists_infinitaryCounting_equiv_cliqueCount_mod`: one-sided
  `(k - 1)`-pebble / `C^{k-1}_{∞ω}` sentence undefinability lower bound for `Clique_k` and
  `#K_k % m` (`k, m ≥ 2`).
* `Cslib.Logic.FO.FiniteVariable.exists_foModTwo_equiv_odd_even_cliqueCount`: unordered
  `FO + MOD_2` undefinability of `k`-clique count parity (`#K_k mod 2`, `k ≥ 2`) at any variable
  count `v`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6, Theorem 6.4
* [J. Nurmonen, *Counting modulo quantifiers on finite structures*][Nurmonen2000]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 8 (Sections 8.1 and 8.4)
-/
