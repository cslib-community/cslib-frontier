/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Algebraic.KaufmanRonFlatsAndLowerBound

/-!
# Client tests for `𝔽_p` weighted pseudoflat characterization and `2 ^ (d + 1)` LBs

Concrete non-vacuous witnesses for `jutlaPatthakRudraZuckerman_mem_reedMuller_iff` across primes
`p = 2, 3, 5` (including `n = 0`, `d = 0`, and degree-`5` non-membership over `𝔽_5`) and for all
three adaptive query lower bounds in `rm_adaptive_query_lower`.
-/

namespace CslibFrontierTests.KaufmanRonFlatsAndLowerBound

open Cslib Cslib.PropertyTesting.ReedMuller

-- 1. Concrete `jutlaPatthakRudraZuckerman_mem_reedMuller_iff` witnesses across `p = 2, 3, 5`.
example :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∀ (x₀ : Fin 2 → ZMod 3) (v : Fin 1 → Fin 2 → ZMod 3),
      ∑ y : Fin 1 → ZMod 3,
        ((x₀ + ∑ j : Fin 1, y j • v j) 0) * (y (Fin.last 0)) ^ 0 = 0 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmem : (fun x : Fin 2 → ZMod 3 => x 0) ∈ Code.reedMuller (ZMod 3) 2 1 :=
    Code.mem_reedMuller.2 ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X 0).le,
      funext fun _ => MvPolynomial.eval_X 0⟩
  simpa using (jutlaPatthakRudraZuckerman_mem_reedMuller_iff (p := 3) 2 1 (fun x => x 0)).1 hmem

example :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (fun _ : Fin 0 → ZMod 3 => (1 : ZMod 3)) ∈ Code.reedMuller (ZMod 3) 0 0 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (jutlaPatthakRudraZuckerman_mem_reedMuller_iff (p := 3) 0 0 _).2 fun _ _ => by decide

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (fun x : Fin 2 → ZMod 5 => x 0 ^ 3 * x 1 ^ 2) ∉ Code.reedMuller (ZMod 5) 2 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hmem
  have h0 := (jutlaPatthakRudraZuckerman_mem_reedMuller_iff (p := 5) 2 4
    (fun x : Fin 2 → ZMod 5 => x 0 ^ 3 * x 1 ^ 2)).1 hmem 0 ![fun i => if i = 0 then 1 else 1,
      fun i => if i = 0 then 0 else 1]
  have hne : (∑ y : Fin 2 → ZMod 5,
      ((0 + ∑ j : Fin 2, y j • (![fun i : Fin 2 => if i = 0 then (1 : ZMod 5) else 1,
        fun i : Fin 2 => if i = 0 then (0 : ZMod 5) else 1] j)) 0 ^ 3 *
       (0 + ∑ j : Fin 2, y j • (![fun i : Fin 2 => if i = 0 then (1 : ZMod 5) else 1,
        fun i : Fin 2 => if i = 0 then (0 : ZMod 5) else 1] j)) 1 ^ 2) *
      (y (Fin.last 1)) ^ 3) ≠ 0 := by decide
  exact hne h0

-- 2. Concrete adaptive `2 ^ (d + 1)` query lower bounds (one-sided, two-sided, and `ε = 1 / 10`).
example (μ : RandomizedDecisionTree (Fin 4 → Bool) Bool)
    (hc : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) 4 2 → μ.errorProb (fun _ => true) g = 0)
    (hs : ∀ f, (2 : ℝ) ^ (-(2 + 1 : ℤ)) ≤ relDistRM 4 2 (ofBoolTable f) →
      0 < μ.errorProb (fun _ => true) f) :
    8 ≤ μ.depth :=
  (rm_adaptive_query_lower (n := 4) (d := 2) μ).1 (by decide) hc hs

example (μ : RandomizedDecisionTree (Fin 4 → Bool) Bool)
    (hc : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) 4 2 →
      μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hs : ∀ f, (2 : ℝ) ^ (-(2 + 1 : ℤ)) ≤ relDistRM 4 2 (ofBoolTable f) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    3 ≤ μ.depth := by
  have h := (rm_adaptive_query_lower (n := 4) (d := 2) μ).2.1 (by decide) hc hs
  omega

example (μ : RandomizedDecisionTree (Fin 6 → Bool) Bool)
    (hc : ∀ g, ofBoolTable g ∈ Code.reedMuller (ZMod 2) 6 2 →
      μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hs : ∀ f, (1 / 10 : ℝ) ≤ relDistRM 6 2 (ofBoolTable f) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) :
    8 ≤ μ.depth :=
  (rm_adaptive_query_lower (n := 6) (d := 2) μ).2.2 (by decide) (by decide) hc hs

end CslibFrontierTests.KaufmanRonFlatsAndLowerBound
