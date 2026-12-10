/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni

/-! # Paul–Tarjan–Celoni `Ω(N / log₂ N)` black-pebbling lower bound -/

register_result "paul-tarjan-celoni-black-pebbling-lower-bound" where
  title := "Paul–Tarjan–Celoni Ω(N / log₂ N) black-pebbling lower bound for fan-in-2 DAGs"
  topic := "space complexity"
  sources := [
    { paper := Savage1998,
      theorem := "Section 10.8, Lemma 10.8.3 and Theorem 10.8.1 (Ω(n / log n) black-pebbling \
        lower bound)",
      locator := "Chapter 10, Section 10.8, Definition 10.8.1, Lemma 10.8.1, Lemma 10.8.3, and \
        Theorem 10.8.1, pp. 484–488 (author-hosted ModelsOfComputation_Chapter10.pdf)" },
    { paper := Nordstrom2015Survey,
      theorem := "Section 7 remark on [PTC77], Definition 7.2, and Proposition 7.3",
      locator := "Section 7, pp. 51–52 (25 March 2015 manuscript, PebblingSurveyTMP.pdf; \
        Theorem 7.1 states the [GT78] black-white bound, and the following paragraph credits \
        [PTC77] for the corresponding black-pebbling bound)" },
    { paper := PaulTarjanCeloni1977,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Pebbling.ptcSink_blackPebblingPrice_gt,
    Cslib.Pebbling.exists_ptcSink_blackPebblingPrice_gt
  ]
  review := .recorded
  scope := "Constructs an infinite family ptcSinkDAG k (k ≥ 8) of finite acyclic directed graphs \
    of in-degree at most 2 on N_k = ptcSize k vertices (2^(k+8) ≤ N_k < 488 * k * 2^k) with a \
    distinguished target vertex ptcSink k whose no-sliding black-pebbling price exceeds \
    N_k / (124928 * log₂ N_k), matching the Hopcroft–Paul–Valiant O(N / log₂ N) upper bound up \
    to a constant factor. Uses non-explicit probabilistic Pinsker concentrators (all \
    superconcentrator and binarization helpers are private), Nordström's no-sliding BlackStep \
    model (differs by at most 1 from Savage's sliding model), and proves the lower bound along the \
    arbitrarily large family ptcSize k at the distinguished target ptcSink k without \
    isolated-vertex padding to every integer n or asserting uniqueness of sinks. Original journal \
    paper PaulTarjanCeloni1977 (Math. Systems Theory 10(1), 239–251) is paywalled; verified \
    firsthand against Savage1998 (§10.8, pp. 484–488) and Nordstrom2015Survey (§7, pp. 51–52)."
