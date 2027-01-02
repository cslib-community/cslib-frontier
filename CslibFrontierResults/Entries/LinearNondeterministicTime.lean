/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime

/-!
# Collected results: sharp linear-time nondeterministic hierarchy
-/

register_result "linear-nondeterministic-time-hierarchy" where
  title := "Sharp linear-time nondeterministic hierarchy: NTIME(n) ⊂ NTIME(n · g(n)) and \
    NTIME(n) ⊂ NTIME(n · log* n)"
  topic := "time complexity"
  sources := [
    { paper := Cook1973,
      theorem := unverified,
      locator := unverified },
    { paper := SeiferasFischerMeyer1978,
      theorem := unverified,
      locator := unverified },
    { paper := Zak1983,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NTIME_id_ssubset_NTIME_of_unbounded,
    Cslib.Complexity.NTIME_id_ssubset_NTIME_mul_logStar
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked for the remaining direct citations (source \
    unavailable; not yet verified): Lean statements and definitions in \
    Hierarchy/LinearNondeterministicTime.lean were inspected and show no internal defects, but \
    Cook1973, SeiferasFischerMeyer1978, and Zak1983 could not be retrieved directly due to \
    publisher paywalls and anti-bot gates. The PaulPippengerSzemerediTrotter1983 FOCS author \
    copy (https://trotter.math.gatech.edu/papers/34.pdf) was checked for historical attribution \
    only."
  scope := "Native multi-tape nondeterministic time (NTIME encBits, constant factors absorbed) \
    over binary words. NTIME_id_ssubset_NTIME_of_unbounded separates NTIME encBits id from \
    NTIME encBits (fun n => n * g n) for every monotone, unbounded g : ℕ → ℕ satisfying \
    ComputableInPolyTime g encNat encUnary (which enforces g n ≤ poly(log n); faster unbounded \
    functions follow immediately by NTIME_mono). NTIME_id_ssubset_NTIME_mul_logStar \
    instantiates this at g n = Nat.logStar n + 1, yielding \
    NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1)). Exact theorem numbers \
    and locators in Cook1973, SeiferasFischerMeyer1978, and Zak1983 are marked unverified pending \
    direct inspection of the primary PDFs. Historical context only: \
    PaulPippengerSzemerediTrotter1983, Lemma 4.2 (printed pp. 434–435, PDF pp. 6–7), separates \
    opposite-polarity alternating classes for time-constructible f and g with f = ω(g). \
    Theorem 4.3 (printed p. 435, PDF p. 7) uses the k = 4 case for deterministic versus \
    nondeterministic linear time, not the same-polarity NTIME hierarchy."
