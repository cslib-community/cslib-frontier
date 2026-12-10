/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup

/-!
# Collected results: PPST multi-pushdown segregator and `Σ₄TIME` speedup
-/

register_result "ppst-multi-pushdown-segregator" where
  title := "Paul–Pippenger–Szemerédi–Trotter: O(r·N / log* N) segregator for multi-pushdown \
    computation graphs"
  topic := "time complexity"
  sources := [
    { paper := PaulPippengerSzemerediTrotter1983,
      theorem := unverified,
      locator := unverified },
    { paper := HopcroftPaulValiant1977,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PPST.exists_segregator_multiPushdown_logStar
  ]
  review := .recorded
  scope := "For every r : ℕ, there exists N₀ ≥ 1 such that every r-pushdown computation DAG \
    G : MultiPushdownGraph r N (a union of r non-crossing DAGs on Fin N) with N ≥ N₀ admits a \
    segregator J : Finset (Fin N) containing ⟨N - 1, _⟩ with \
    #J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2 and every surviving ancestor cone bounded by \
    #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1). Exact theorem numbers \
    and locators in PaulPippengerSzemerediTrotter1983 and HopcroftPaulValiant1977 are marked \
    unverified pending direct inspection of the primary PDFs."

register_result "ppst-dtime-sigma-four-speedup" where
  title := "Paul–Pippenger–Szemerédi–Trotter: DTIME(t) within Σ₄TIME(n + t / log* t)"
  topic := "time complexity"
  sources := [
    { paper := PaulPippengerSzemerediTrotter1983,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar,
    Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id
  ]
  review := .recorded
  scope := "Native deterministic multi-tape Turing machines (DTIME encBits t, arbitrary fixed \
    number of work tapes, constant factors absorbed) simulated in 4-alternation time \
    (SigmaKTIME 4 encBits). DTIME_subset_SigmaFourTIME_div_logStar proves \
    DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1)) for \
    every t : ℕ → ℕ with no time-constructibility hypothesis and without assuming t n ≥ n \
    (the explicit n + term absorbs linear input reading). \
    DTIME_mul_logStar_subset_SigmaFourTIME_id derives the linear-time corollary \
    DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id. Exact theorem \
    numbers and locators in PaulPippengerSzemerediTrotter1983 are marked unverified pending \
    direct inspection of the primary PDF."
