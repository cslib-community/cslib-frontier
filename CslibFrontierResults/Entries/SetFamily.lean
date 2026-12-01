/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SetFamily.CoverFree
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaDensity

/-!
# Cover-free families and Kruskal–Katona slice-density bounds
-/

register_result "cover-free-ground-set-lower" where
  title := "Explicit-constant ground-set lower bound for r-cover-free set families"
  topic := "combinatorics"
  sources := [
    { paper := Ruszinko1994, theorem := "Theorem 3.1",
      locator := "Section 3, eq. (6), pp. 307–308 (REAL MTA published PDF)" }
  ]
  theorems := [Cslib.Combinatorics.SetFamily.coverFree_groundSet_lower]
  scope := "For any finite ground set S, r ≥ 2, and r-cover-free family F ⊆ 2^S with |F| ≥ r ^ 2, \
    proves the non-asymptotic bound (1 / 64) * r ^ 2 * log₂ |F| / log₂ r ≤ |S| (equivalently \
    log₂ |F| / |S| ≤ 64 log₂ r / r ^ 2). The leading constant 1 / 64 is weaker than Ruszinkó's \
    asymptotic 1 / 8 (rate 8 log₂ r / r ^ 2, Theorem 3.1), Füredi's 1 / 4 (Furedi1996, primary \
    text not inspected), and D'yachkov–Rykov's 1 / 2 (DyachkovRykov1982, primary text not \
    inspected). The companion theorem coverFree_boundary_counterexample witnesses that r + 1 ≤ |F| \
    does not suffice for any positive constant c."

register_result "kruskal-katona-density" where
  title := "Real-exponent slice-density Kruskal–Katona inequalities and iterated shadow bounds"
  topic := "combinatorics"
  sources := [
    { paper := ODonnellWimmer2013, theorem := "Kruskal-Katona Corollary",
      locator := "CMU preprint (2009-08-15), §1.2, p. 3 and footnote 5" },
    { paper := Katona1968, theorem := "Theorem 1",
      locator := "§2, p. 189 (REAL MTA published PDF)" }
  ]
  theorems := [
    Cslib.Combinatorics.SetFamily.kruskalKatona_lower_sharp,
    Cslib.Combinatorics.SetFamily.kruskalKatona_upper_sharp,
    Cslib.Combinatorics.SetFamily.kruskalKatona_lower,
    Cslib.Combinatorics.SetFamily.kruskalKatona_upper,
    Cslib.Combinatorics.SetFamily.kruskalKatona_iterUpper,
    Cslib.Combinatorics.SetFamily.kruskalKatona_iterLower
  ]
  scope := "On Cslib.BitString n with layer measure μ_k(A) = |A ∩ weightLayer n k| / C(n, k), \
    kruskalKatona_lower_sharp (2 ≤ k ≤ n) and kruskalKatona_upper_sharp (k + 2 ≤ n) prove the \
    real-exponent slice-density bounds μ_k(A)^(1 - 1/k) ≤ μ_{k - 1}(∂^d A) and \
    μ_k(A)^(1 - 1/(n - k)) ≤ μ_{k + 1}(∂^u A) stated in ODonnellWimmer2013 (credited there to \
    Bollobás–Thomason 1987). These are strictly weaker real-exponent consequences of the exact \
    cascade Kruskal–Katona theorem (Katona1968 §2 Theorem 1; Kruskal1963; exact form already in \
    Mathlib as Finset.kruskal_katona). The uniform-exponent bounds kruskalKatona_lower / \
    kruskalKatona_upper relax the exponent to 1 - 1/n for 2 ≤ n, and kruskalKatona_iterUpper / \
    kruskalKatona_iterLower iterate them to (1 - 1/n)^t (relaxed from telescoping (k - t)/k and \
    (n - k - t)/(n - k)). All operations restrict A to weightLayer n k, so every bound holds for \
    arbitrary A : Finset (BitString n)."
