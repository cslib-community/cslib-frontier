/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Arthur's tests in a quasi-polynomial protocol are small

Arthur's test of a fixed proof, a Boolean function of his coins, has `2 ^ O((log n) ^ K)` gates,
uniformly in the instance and the proof: Arthur is polynomial-time in the instance, the advice,
the proof and the coins together, all of which have quasi-polynomial length. This is the size of
the test that the generator of the derandomizer has to fool
([Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]; compare
`Cslib.Complexity.EasyWitness.exists_complexity_test_le` for polynomial verifiers).

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_test_le`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **Arthur's tests are small.** For a protocol `M` there are `K₁` and `K₂` such that, for every
instance `z` of at least two bits and every proof `π`, the Boolean function of the coins
`r ↦ M.arthur (z, M.advice |z|, π, r)` has at most `2 ^ (K₁ (log₂ |z| + 1) ^ K₂)` gates: the
circuit for Arthur on inputs of the given length has polynomial size, and fixing the instance, the
advice and the proof as constants costs two gates. -/
theorem exists_test_le (M : QPMA) :
    ∃ K₁ K₂ : ℕ, ∀ (z : List Bool) (π : Fin (M.proofLen z.length) → Bool), 2 ≤ z.length →
      complexity interpretation (single fun r : BitString (M.coinLen z.length) =>
        M.arthur ⟨z, M.advice z.length, List.ofFn π, List.ofFn r⟩) ≤
        2 ^ (K₁ * (Nat.log 2 z.length + 1) ^ K₂) := by
  obtain ⟨L, hL, hVL⟩ := PPoly.exists_of_polyTime M.arthur_polyTime
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  refine ⟨1, 2 * c + max M.k 1 + 24, fun z π hz => ?_⟩
  have hu : 2 ≤ Nat.log 2 z.length + 1 := by
    have : 1 ≤ Nat.log 2 z.length := Nat.log_pos (by norm_num) hz
    omega
  obtain ⟨u, hu_def⟩ : ∃ u, u = Nat.log 2 z.length + 1 := ⟨_, rfl⟩
  rw [← hu_def] at hu ⊢
  -- the test is a slice of `L` with the instance, the advice and the proof hardwired
  set pre := delimit z ++ (delimit (M.advice z.length) ++ delimit (List.ofFn π)) with hpre
  let L1 : Language Bool := {v | M.arthur ⟨z, M.advice z.length, List.ofFn π, v⟩ = true}
  have hfun : (fun r : BitString (M.coinLen z.length) =>
      M.arthur ⟨z, M.advice z.length, List.ofFn π, List.ofFn r⟩) =
      L1.slice (M.coinLen z.length) := by
    funext r
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    exact Iff.rfl
  have h1 := complexity_slice_le_of_prefix_of_le (L := L1) (M := L) (n := M.coinLen z.length)
    (a := pre.length + 1) (K := 1) pre (fun v _ => by
      change M.arthur ⟨z, M.advice z.length, List.ofFn π, v⟩ = true ↔ _
      rw [hVL]
      have hw : encInp ⟨z, M.advice z.length, List.ofFn π, v⟩ = pre ++ v := by
        simp [hpre, encInp_apply, encInpFields, encProd_apply]
      rw [hw]) hc (by rw [pow_one]; nlinarith)
  -- the bound is quasi-polynomial
  have hlen : pre.length = 2 * z.length + 1 +
      ((2 * (M.advice z.length).length + 1) + (2 * M.proofLen z.length + 1)) := by
    simp [hpre]
  have hnu : z.length + 1 ≤ 2 ^ u := by rw [hu_def]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hk : u ^ M.k ≤ u ^ max M.k 1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h1u : u ≤ u ^ max M.k 1 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ u) (le_max_right M.k 1)
  have hadv : (M.advice z.length).length ≤ u ^ M.k := by
    rw [hu_def]; exact M.advice_le z.length
  have hpm : M.proofLen z.length + M.coinLen z.length ≤ 2 ^ u ^ M.k := by
    rw [hu_def]; exact M.len_le z.length
  have hP1 : 2 ^ u ≤ 2 ^ u ^ max M.k 1 := Nat.pow_le_pow_right (by norm_num) h1u
  have hP2 : 2 ^ u ^ M.k ≤ 2 ^ u ^ max M.k 1 := Nat.pow_le_pow_right (by norm_num) hk
  have hP3 : u ^ M.k < 2 ^ u ^ M.k := Nat.lt_two_pow_self
  have hP4 : 1 ≤ 2 ^ u ^ max M.k 1 := Nat.one_le_two_pow
  have hX : QuasiPolyBound u (pre.length + M.coinLen z.length + 1) (max M.k 1 + 16) := by
    refine QuasiPolyBound.of_le_mul hu ?_
    omega
  have hX1 : QuasiPolyBound u (pre.length + 1) (max M.k 1 + 16) := (by omega : _ ≤ _).trans hX
  have hX2 : QuasiPolyBound u (M.coinLen z.length + 1) (max M.k 1 + 16) :=
    (by omega : _ ≤ _).trans hX
  have t := (((QuasiPolyBound.const hu c).mul hu (hX1.pow hu c)).add hu
    (QuasiPolyBound.const hu 2)).mul hu (hX2.pow hu (1 * c))
  rw [hfun, one_mul]
  exact h1.trans (QuasiPolyBound.mono hu t (by omega))

end Cslib.Complexity.EasyWitness.QuasiPoly
