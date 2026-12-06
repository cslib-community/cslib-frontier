/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Communication.NOF.Discrepancy
import CslibFrontier.Computability.Communication.NOF.ExactlyN
import CslibFrontier.Computability.Communication.NOF.ExactlyNUpperBound

/-!
# Tests for leaves of number-on-forehead protocols and Exactly-N

Leaf counts and leaves of a small protocol, a leaf seen as a cylinder intersection, checked
instances of `NOF.exactlyN`, the edge case `N = 0` where Exactly-N is constant, a lower bound from
the definition at `N = 1`, the trivial upper bound, and nonvacuity of the corners-theorem
hypothesis of `NOF.ExactlyN.lt_ecomplexityFun`.
-/

open Cslib Cslib.Communication Cslib.Communication.NOF Filter

namespace CommunicationNOFExactlyNTests

/-! ### Leaves -/

/-- Player `0` announces the conjunction of the bits it sees, then player `1` announces `x 0`. -/
private def twoRounds : NOF.Protocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun v => v ⟨1, by decide⟩ && v ⟨2, by decide⟩) (.output false)
    (.speak 1 (fun v => v ⟨0, by decide⟩) (.output false) (.output true))

example : twoRounds.leafCount = 3 := by
  simp [twoRounds]

/-- The input `(1, 1, 1)` reaches the rightmost leaf. -/
example : (twoRounds.leaf ![true, true, true] : ℕ) = 2 := by
  simp [twoRounds]

/-- The input `(1, 0, 1)` reaches the leftmost leaf. -/
example : (twoRounds.leaf ![true, false, true] : ℕ) = 0 := by
  simp [twoRounds]

/-- The inputs reaching a leaf form a cylinder intersection. -/
example (l : Fin twoRounds.leafCount) :
    IsCylinderIntersection {x : Fin 3 → Bool | twoRounds.leaf x = l} :=
  twoRounds.isCylinderIntersection_leaf l

/-! ### Exactly-N -/

example : exactlyN 5 ![1, 2, 2] = true := exactlyN_eq_true_iff.mpr (by decide)

example : exactlyN 5 ![1, 2, 3] = false := by
  rw [Bool.eq_false_iff, ne_eq, exactlyN_eq_true_iff]
  decide

/-- With `N = 0` every input is `(0, 0, 0)`, so Exactly-0 is constant and needs no bits. -/
example : NOF.Protocol.ecomplexityFun (exactlyN 0) = 0 := by
  refine nonpos_iff_eq_zero.mp (ViewProtocol.ecomplexityFun_le_iff (k := 0) |>.mpr
    ⟨.output true, funext fun x => ?_, le_rfl⟩)
  rw [ViewProtocol.run_output, eq_comm, exactlyN_eq_true_iff]
  simp only [Fin.val_eq_zero, add_zero]

/-- Exactly-1 is not constant, so every protocol computing it writes a bit. -/
example : 1 ≤ NOF.Protocol.ecomplexityFun (exactlyN 1) := by
  refine ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  cases p with
  | output z =>
    have h0 := congrFun hp ![0, 0, 0]
    have h1 := congrFun hp ![1, 0, 0]
    simp only [ViewProtocol.run_output] at h0 h1
    have h0' : exactlyN 1 ![0, 0, 0] = false := by
      rw [Bool.eq_false_iff, ne_eq, exactlyN_eq_true_iff]
      decide
    have h1' : exactlyN 1 ![1, 0, 0] = true := exactlyN_eq_true_iff.mpr (by decide)
    exact absurd ((h0.trans h0').symm.trans (h1.trans h1')) (by decide)
  | speak i send p₀ p₁ => simp

/-- The trivial upper bound: Exactly-N has finite communication complexity. -/
example : NOF.Protocol.ecomplexityFun (exactlyN 10) ≤ 11 := ExactlyN.ecomplexityFun_le 10

/-! ### The corners-theorem lower bound -/

/-- The hypothesis of the lower bound holds for all large `N`, so the bound is not vacuous. -/
example (c : ℕ) : ∃ N, cornersTheoremBound ((2 ^ c : ℝ)⁻¹ / 9) ≤ N / 2 + 1 :=
  ⟨2 * cornersTheoremBound ((2 ^ c : ℝ)⁻¹ / 9), by omega⟩

/-- For every `c`, Exactly-N needs more than `c` bits once `N` is large. -/
example (c : ℕ) : ∀ᶠ N in atTop, (c : ℕ∞) < NOF.Protocol.ecomplexityFun (exactlyN N) :=
  ENat.tendsto_nhds_top_iff_natCast_lt.mp ExactlyN.tendsto_ecomplexityFun c

/-- In particular, Exactly-N needs more than `c` bits when `N` is twice the corners bound. -/
example (c : ℕ) :
    (c : ℕ∞) <
      NOF.Protocol.ecomplexityFun (exactlyN (2 * cornersTheoremBound ((2 ^ c : ℝ)⁻¹ / 9))) :=
  ExactlyN.lt_ecomplexityFun (by omega)

/-! ### Coloring converse and public-coin protocol boundary witnesses -/

/-- The `N = 1` triangle `{(0, 0), (1, 0), (0, 1)}` is corner-free `2`-colored by `p.1 + p.2`
modulo `2`: `(0, 0)` has color `0` while `(1, 0)` and `(0, 1)` have color `1`, so
`ExactlyN.coloringProtocol 1` computes `exactlyN 1` directly with depth at most `4`. -/
example :
    let col : ℕ × ℕ → Fin 2 := fun p => ⟨(p.1 + p.2) % 2, Nat.mod_lt _ (by decide)⟩
    (ExactlyN.coloringProtocol 1 col).run = exactlyN 1 ∧
      (ExactlyN.coloringProtocol 1 col).depth ≤ 4 := by
  intro col
  refine ⟨ExactlyN.run_coloringProtocol fun k x₁ y₁ x₂ y₂ ⟨⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, hs⟩ => ?_,
    (ExactlyN.depth_coloringProtocol_le 1 col).trans (by decide)⟩
  have c1 : (x₁ + y₁) % 2 = (x₂ + y₁) % 2 := by
    have := congrArg Fin.val (e1.trans e3.symm); simpa [col] using this
  have c2 : (x₁ + y₂) % 2 = (x₂ + y₁) % 2 := by
    have := congrArg Fin.val (e2.trans e3.symm); simpa [col] using this
  omega

/-- At `N = 100`, the Behrend protocol uses at most `19` bits, beating the trivial `101`-bit
bound. -/
example : NOF.Protocol.ecomplexityFun (exactlyN 100) ≤ 19 := by
  have hlog : Nat.log 2 (100 + 1) < 7 :=
    Nat.log_lt_of_lt_pow (by decide) (by decide : 100 + 1 < 2 ^ 7)
  have hsqrt : Nat.sqrt (Nat.log 2 (100 + 1)) ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ Nat.sqrt (Nat.log 2 (100 + 1)) := by omega
    have hsq := (Nat.mul_le_mul h3 h3).trans (Nat.sqrt_le (Nat.log 2 (100 + 1)))
    omega
  exact (ExactlyN.ecomplexityFun_le_behrend 100).trans
    (by exact_mod_cast (by omega : 4 * Nat.sqrt (Nat.log 2 (100 + 1)) + 11 ≤ 19))

/-- At `N = 1` and `k = 2`, `publicCoinProtocol 1 2` has depth at most `4` and computes
`exactlyN 1` with error at most `(1 / 2) ^ 2`; in general the `1 / 3`-error public-coin complexity
stays at most `4` while deterministic complexity tends to infinity. -/
example :
    (ExactlyN.publicCoinProtocol 1 2).depth ≤ 4 ∧
      (ExactlyN.publicCoinProtocol 1 2).Solves ((1 / 2) ^ 2)
        (fun x z => exactlyN 1 x = z) Set.univ ∧
      NOF.PublicCoin.ecomplexityFun (1 / 3) (exactlyN 100) ≤ 4 :=
  ⟨ExactlyN.depth_publicCoinProtocol_le 1 2, ExactlyN.solves_publicCoinProtocol 1 2,
    ExactlyN.publicCoin_ecomplexityFun_one_third_le 100⟩

end CommunicationNOFExactlyNTests
