/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann

/-!
# Collected results: Streaming Wiedemann and coordinate-adaptive Krylov solvers on WordRAM
-/

register_result "wiedemann-sparse-linear-solving-wordram" where
  title := "Two-pass streaming Wiedemann and coordinate-adaptive Krylov sparse linear solvers"
  topic := "algorithms"
  sources := [
    { paper := Wiedemann1986,
      theorem := unverified,
      locator := unverified },
    { paper := Berlekamp1968,
      theorem := unverified,
      locator := unverified },
    { paper := Massey1969,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylov_solvable_iff,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_isKrylovSeparating,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_invertible_krylov_blind_of_card_lt,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamCode_exec,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamProgram_executesList,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.wiedemannStreamProgram_computesListInTime,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovCode_exec,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram_executesList,
    Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram_computesListInTime
  ]
  review := .recorded
  scope := "Algebraic Krylov minimal-polynomial theorems hold over arbitrary fields K (including \
    universal existence of a separating functional exists_isKrylovSeparating and the sharp \
    oblivious-projection lower bound exists_invertible_krylov_blind_of_card_lt). Compiled \
    deterministic, width-independent WordRAM programs (Program .standard 32, \
    not_readsWidth_* / isRandFree_*) solve canonical CSR SparseModPSystem inputs over prime fields \
    ZMod p (including p = 2 and n = 0) in O(n + m) scratch space under fitting word widths \
    Fits w (p^2 + p + 4) and Fits w (dbase + 10n + 24/32): wiedemannStreamProgram runs in \
    O((n + 1)(n + m) + (n + 1) log p) time taking a deterministic caller-supplied projection u \
    (certified whenever IsUnit det and IsKrylovSeparating A b u, rather than Wiedemann's \
    randomized sampling over general GF(q)); adaptiveKrylovProgram runs unconditionally with zero \
    randomness in O((d + 1) n (n + m) + (d + 1) log p) time (d = deg(minpolyVec A b) ≤ n) and \
    recovers minpolyVec A b. Primary PDF locators for Wiedemann1986, Berlekamp1968, and Massey1969 \
    are unverified."
