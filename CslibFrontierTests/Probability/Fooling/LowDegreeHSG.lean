/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.LowDegreeHSG
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Client Tests: Low-Degree Polynomial Hitting Set Generators

Exercises the public API of `CslibFrontier.Probability.Fooling.LowDegreeHSG` (plain `import`, no
`import all`, no `native_decide`):
* Concrete numerical seed-length and hitting-set cardinality wins strictly beating `n`, `|F| ^ n`,
  and `(d + 1) ^ n`.
* Genuine nontrivial-regime witnesses where seed length is strictly smaller than `n` and the
  hitting-set cardinality strictly beats `(d + 1) ^ n`, retaining the full density / `IsHittingSet`
  guarantees (`(512, 2, 1)` on `𝔽₂` with `253 < 512`; `(ZMod 11, 300, 2)` with
  `11 ^ 105 < 3 ^ 300`).
* Small-`n` concrete polynomial smoke checks (explicitly small-`n` API sanity checks where seed
  length exceeds `n`, not nontrivial-seed witnesses).
* Standard-axiom audits (`propext`, `Classical.choice`, `Quot.sound`) on every headline theorem.
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG

open Cslib Cslib.BitString Cslib.Circuits.Arithmetic Finset

/-! ### 1. Numerical Seed-Length and Cardinality Wins -/

example : f2HSGSeedLen 512 2 1 = 253 ∧ f2HSGSeedLen 512 2 1 < 512 := by
  decide

example : f2HSGSeedLen 2048 3 3 = 567 ∧ f2HSGSeedLen 2048 3 3 < 2048 := by
  decide

example : f2HSGSeedLen 4096 4 4 = 812 ∧ f2HSGSeedLen 4096 4 4 < 4096 := by
  decide

example : largeFieldSeedExp 11 300 2 1 = 105 ∧ largeFieldSeedExp 11 300 2 1 < 300 := by
  decide

/-- At `q = 11`, `d = 2`, `t = 1`, `n = 300`, the elementary large-field HSG has seed cardinality
`11 ^ 105`, strictly beating both `11 ^ 300` and the trivial interpolation grid `(2 + 1) ^ 300`. -/
example : 11 ^ largeFieldSeedExp 11 300 2 1 < (2 + 1) ^ 300 := by
  rw [show largeFieldSeedExp 11 300 2 1 = 105 by decide]
  have h2 : 11 ^ 105 < 16 ^ 105 := Nat.pow_lt_pow_left (by decide) (by decide)
  have h3 : 16 ^ 105 = (2 ^ 7) ^ 60 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
  have h4 : (2 ^ 7) ^ 60 < (3 ^ 5) ^ 60 := Nat.pow_lt_pow_left (by decide) (by decide)
  have h5 : (3 ^ 5) ^ 60 = (2 + 1) ^ 300 := by rw [← pow_mul]
  omega

/-! ### 2. Nontrivial-Regime Witnesses (Seed Strictly Shorter Than `n`) -/

/-- **Nontrivial-regime `𝔽₂`-HSG witness at `(n, d, t) = (512, 2, 1)`**: seed length `253 < 512`,
retaining the full universal density guarantee `(1 - 1/2) * (1/2)^2 = 1/8` over all nonzero
degree-`≤ 2` polynomials on `BitString 512`, and witnessing on `x₀ x₁`. -/
example :
    f2HSGSeedLen 512 2 1 = 253 ∧
    f2HSGSeedLen 512 2 1 < 512 ∧
    ∃ G : BitString (f2HSGSeedLen 512 2 1) → BitString 512,
      (∀ P : BitString 512 → ZMod 2, P ∈ lowDegree (ZMod 2) (Fin 512) 2 → P ≠ 0 →
        (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 ≤
          (#{s : BitString (f2HSGSeedLen 512 2 1) | P (G s) = 1} : ℝ) /
            2 ^ f2HSGSeedLen 512 2 1) ∧
      (1 / 8 : ℝ) ≤
        (#{s : BitString (f2HSGSeedLen 512 2 1) |
            monomial (ZMod 2) ({0, 1} : Finset (Fin 512)) (G s) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 512 2 1 ∧
      ∃ s, monomial (ZMod 2) ({0, 1} : Finset (Fin 512)) (G s) = 1 := by
  obtain ⟨G, hG⟩ := exists_f2_lowDegree_hsg 512 2 1
  let P : BitString 512 → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 512))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 512) 2 :=
    monomial_mem_lowDegree (R := ZMod 2) (Finset.card_le_two)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 512 => true)
    simp [P, monomial_apply] at h1
  have hdens := hG P hP_mem hP_ne
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 = (1 / 8 : ℝ) := by norm_num
  exact ⟨by decide, by decide, G, hG, hnorm ▸ hdens,
    exists_f2_lowDegree_hitting_point (by decide) hdens⟩

/-- **Nontrivial-regime large-field `IsHittingSet` witness at `(ZMod 11, n = 300, d = 2)`**:
retains the full `IsHittingSet` guarantee with cardinality `H.card ≤ 11 ^ 105 < 3 ^ 300` (strictly
beating the trivial interpolation grid `(d + 1) ^ n`), and witnesses on `x₀ x₂ - x₁²` over
`Fin 300`. -/
example :
    largeFieldSeedExp 11 300 2 1 = 105 ∧
    ∃ H : Finset (Fin 300 → ZMod 11),
      H.card ≤ 11 ^ largeFieldSeedExp 11 300 2 1 ∧
      H.card < 3 ^ 300 ∧
      IsHittingSet H {P : MvPolynomial (Fin 300) (ZMod 11) | P.totalDegree ≤ 2} ∧
      ∃ a ∈ H, MvPolynomial.eval a
        (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 300) (ZMod 11)) ≠ 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Q : MvPolynomial (Fin 300) (ZMod 11) :=
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  have hQ_deg : Q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h0 := MvPolynomial.totalDegree_X (R := ZMod 11) (0 : Fin 300)
      have h2 := MvPolynomial.totalDegree_X (R := ZMod 11) (2 : Fin 300)
      omega
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_X (R := ZMod 11) (1 : Fin 300)
      omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 300 => if i = 1 then (0 : ZMod 11) else 1))
      h0
    simp [Q] at hev
  have hdq : 2 < Fintype.card (ZMod 11) := by simp [ZMod.card]
  obtain ⟨H, hcard, hhit⟩ := exists_largeField_lowDegree_isHittingSet (ZMod 11) 300 2 hdq
  rw [ZMod.card] at hcard
  have hexp : largeFieldSeedExp 11 300 2 1 = 105 := by decide
  have hpow_lt : 11 ^ 105 < 3 ^ 300 := by
    have h2 : 11 ^ 105 < 16 ^ 105 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h3 : 16 ^ 105 = (2 ^ 7) ^ 60 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]
    have h4 : (2 ^ 7) ^ 60 < (3 ^ 5) ^ 60 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h5 : (3 ^ 5) ^ 60 = 3 ^ 300 := by rw [← pow_mul]
    omega
  have hlt : H.card < 3 ^ 300 := lt_of_le_of_lt hcard (hexp ▸ hpow_lt)
  exact ⟨hexp, H, hcard, hlt, hhit, hhit Q hQ_deg hQ_ne⟩

/-! ### 3. Small-`n` Concrete Polynomial Smoke Checks (Seed Length Exceeds `n`) -/

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 2 1 = 99 > 4`): checks
density bound `≥ (1 - 1/2) * (1/2)^2 = 1/8` and hitting on `x₀ x₁`. -/
example :
    ∃ G : BitString (f2HSGSeedLen 4 2 1) → BitString 4,
      (1 / 8 : ℝ) ≤
        (#{s : BitString (f2HSGSeedLen 4 2 1) |
            monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) (G s) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 4 2 1 ∧
      ∃ s, monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) (G s) = 1 := by
  obtain ⟨G, hG⟩ := exists_f2_lowDegree_hsg 4 2 1
  let P : BitString 4 → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 2 :=
    monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 4 => true)
    simp [P, monomial_apply] at h1
  have hdens := hG P hP_mem hP_ne
  refine ⟨G, ?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 2 = (1 / 8 : ℝ) := by norm_num
  exact hnorm ▸ hdens

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 2 2 = 126 > 4`): checks
density bound `≥ (1 - 1/4) * (1/2)^2 = 3/16` and hitting on quadratic `x₀ x₁ + x₂ x₃`. -/
example :
    ∃ G : BitString (f2HSGSeedLen 4 2 2) → BitString 4,
      (3 / 16 : ℝ) ≤
        (#{s : BitString (f2HSGSeedLen 4 2 2) |
            (monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) +
              monomial (ZMod 2) ({2, 3} : Finset (Fin 4))) (G s) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 4 2 2 ∧
      ∃ s, (monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) +
          monomial (ZMod 2) ({2, 3} : Finset (Fin 4))) (G s) = 1 := by
  obtain ⟨G, hG⟩ := exists_f2_lowDegree_hsg 4 2 2
  let P : BitString 4 → ZMod 2 :=
    monomial (ZMod 2) ({0, 1} : Finset (Fin 4)) + monomial (ZMod 2) ({2, 3} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 2 :=
    Submodule.add_mem _
      (monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1} : Finset (Fin 4)).card ≤ 2))
      (monomial_mem_lowDegree (R := ZMod 2) (by decide : ({2, 3} : Finset (Fin 4)).card ≤ 2))
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun i : Fin 4 => decide (i.val < 2))
    simp [P, monomial_apply] at h1
  have hdens := hG P hP_mem hP_ne
  refine ⟨G, ?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 = (3 / 16 : ℝ) := by norm_num
  rw [← hnorm]
  exact hdens

/-- Small-`n` polynomial smoke check (`n = 4`, where `f2HSGSeedLen 4 3 1 = 135 > 4`): checks
density bound `≥ (1 - 1/2) * (1/2)^3 = 1/16` and hitting on degree-3 monomial `x₀ x₁ x₂`. -/
example :
    ∃ G : BitString (f2HSGSeedLen 4 3 1) → BitString 4,
      (1 / 16 : ℝ) ≤
        (#{s : BitString (f2HSGSeedLen 4 3 1) |
            monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4)) (G s) = 1} : ℝ) /
          2 ^ f2HSGSeedLen 4 3 1 ∧
      ∃ s, monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4)) (G s) = 1 := by
  obtain ⟨G, hG⟩ := exists_f2_lowDegree_hsg 4 3 1
  let P : BitString 4 → ZMod 2 := monomial (ZMod 2) ({0, 1, 2} : Finset (Fin 4))
  have hP_mem : P ∈ lowDegree (ZMod 2) (Fin 4) 3 :=
    monomial_mem_lowDegree (R := ZMod 2) (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun _ : Fin 4 => true)
    simp [P, monomial_apply] at h1
  have hdens := hG P hP_mem hP_ne
  refine ⟨G, ?_, exists_f2_lowDegree_hitting_point (by decide) hdens⟩
  have hnorm : (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 3 = (1 / 16 : ℝ) := by norm_num
  exact hnorm ▸ hdens

/-- Small-`n` direct-API smoke check (`n = 3`, `K = F = ZMod 11`, `τ = id`, zero extension field
needed since `2 * 3 ≤ 11`): exercises `largeFieldLinearGen_density_ge` directly on `x₀ x₂ - x₁²`,
achieving density `≥ (1 - 1/2) * (1 - 2/11) = 9/22`. -/
example :
    (9 / 22 : ℝ) ≤
      (#{p : (Fin (largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) → ZMod 11 × ZMod 11) ×
            (Fin (largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) → ZMod 11) |
          MvPolynomial.eval (largeFieldLinearGen (LinearMap.id : ZMod 11 →ₗ[ZMod 11] ZMod 11) p)
            (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
              MvPolynomial (Fin 3) (ZMod 11)) ≠ 0} : ℝ) /
        ((Fintype.card (ZMod 11 × ZMod 11) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1 *
          (Fintype.card (ZMod 11) : ℝ) ^ largeFieldNumDirs (Fintype.card (ZMod 11)) 2 1) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Q : MvPolynomial (Fin 3) (ZMod 11) :=
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  have hQ_deg : Q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h0 := MvPolynomial.totalDegree_X (R := ZMod 11) (0 : Fin 3)
      have h2 := MvPolynomial.totalDegree_X (R := ZMod 11) (2 : Fin 3)
      omega
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_X (R := ZMod 11) (1 : Fin 3)
      omega
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0, 1]) h0
    simp [Q] at hev
  have hτ : (LinearMap.id : ZMod 11 →ₗ[ZMod 11] ZMod 11) ≠ 0 := by
    intro h0
    have := congrArg (fun f : ZMod 11 →ₗ[ZMod 11] ZMod 11 => f 1) h0
    simp at this
  have hK : 2 * 3 ≤ Fintype.card (ZMod 11) := by simp [ZMod.card]
  have hdq : 2 < Fintype.card (ZMod 11) := by simp [ZMod.card]
  have hdens := largeFieldLinearGen_density_ge (t := 1) hτ hK hdq hQ_deg hQ_ne
  have hval : (1 - (1 / 2 : ℝ) ^ 1) * (1 - (2 : ℝ) / Fintype.card (ZMod 11)) = (9 / 22 : ℝ) := by
    rw [ZMod.card]
    norm_num
  exact hval.symm.le.trans hdens

/-! ### 4. Standard-Axiom Audits -/

/--
info: 'Cslib.BitString.card_filter_lowDegree_ne_zero_ge' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.card_filter_lowDegree_ne_zero_ge

/--
info: 'Cslib.BitString.exists_lowDegree_density_le' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_lowDegree_density_le

/--
info: 'Cslib.BitString.prob_pos_iterState_le' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.prob_pos_iterState_le

/--
info: 'Cslib.BitString.linearCombGen_density_ge' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.linearCombGen_density_ge

/--
info: 'Cslib.BitString.exists_f2_lowDegree_hsg' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_f2_lowDegree_hsg

/--
info: 'Cslib.BitString.exists_f2_lowDegree_hitting_point' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.exists_f2_lowDegree_hitting_point

/--
info: 'Cslib.Circuits.Arithmetic.exists_largeField_density_le' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.exists_largeField_density_le

/--
info: 'Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge

/--
info: 'Cslib.Circuits.Arithmetic.exists_largeField_lowDegree_hsg' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.exists_largeField_lowDegree_hsg

/--
info: 'Cslib.Circuits.Arithmetic.exists_largeField_lowDegree_isHittingSet' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.exists_largeField_lowDegree_isHittingSet

/--
info: 'Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG
