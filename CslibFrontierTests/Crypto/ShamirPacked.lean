/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed
public import Mathlib.Algebra.Field.ZMod

/-!
# Packed Shamir Secret Sharing: Concrete Instances and Negative Witnesses

Concrete checked instances for `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed` over
`ZMod 11` with `ℓ = 2` secrets (`secretPoint = ![0, 10]`, i.e. `{0, -1}`), privacy threshold
`t = 1`, polynomial degree `d = 2`, and `n = 5` parties (`partyPoint = ![1, 2, 3, 4, 5]`):

* Exact SIMD reconstruction of 2-element secret vectors from `d + 1 = 3` parties (`{0, 1, 2}` and
  `{2, 3, 4}`).
* Exact SIMD additive homomorphism and Hadamard multiplicative homomorphism (`2 * d + 1 = 5 ≤ n`,
  reconstructed from `Finset.univ`).
* Exact `1`-threshold privacy equality for single-party coalitions `{0}` and `{3}`, plus consistency
  with `Shamir.share` via `PackedParams.ofShamirParams`.
* Negative witnesses in the ramp gap (`t = 1 < |U| = 2 < d + 1 = 3` for `U = {0, 1}`):
  1. Non-uniformity (`packShare_not_uniform_of_threshold_lt`).
  2. Linear leakage (`packShare r s 1 - 3 * packShare r s 0 = s 1 - 3 * s 0`), proving
     `viewDist` distinguishes `![0, 0]` from `![1, 0]`.
  3. Reconstruction impossibility (explicit colliding views for `![0, 0]` and `![1, 3]`).
-/

public section

namespace CslibFrontierTests.Crypto.ShamirPacked

open Finset
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Franklin–Yung `(ℓ = 2, t = 1, d = 2, n = 5)` packed Shamir parameters over `ZMod 11`. -/
@[expose] def params11 : PackedParams (ZMod 11) (Fin 2) (Fin 5) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint := ![0, 10]
  secretPoint_injective := by decide
  partyPoint i := (i.val + 1 : ZMod 11)
  partyPoint_injective := by decide
  disjoint_points := by decide

theorem params11_paddingDim : params11.paddingDim = 1 := by decide

/-- Two-out-of-five standard Shamir parameters over `ZMod 11` for testing `ofShamirParams`. -/
def shamir11 : Params (ZMod 11) (Fin 5) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 11)
  point_injective := by decide
  point_nonzero := by decide

theorem shamir11_bridge (r : PackedRandomness (PackedParams.ofShamirParams shamir11))
    (s : Unit → ZMod 11) (i : Fin 5) :
    packShare (PackedParams.ofShamirParams shamir11) r s i = share shamir11 r (s ()) i :=
  packShare_ofShamirParams shamir11 r s i

/-! ### SIMD reconstruction and homomorphisms -/

theorem zmod11_reconstruct_012 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packReconstruct params11 {0, 1, 2} (fun i => packShare params11 r s i) = s :=
  packReconstruct_packShare_eq params11 r s (by decide)

theorem zmod11_reconstruct_234 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packReconstruct params11 {2, 3, 4} (fun i => packShare params11 r s i) = s :=
  packReconstruct_packShare_eq params11 r s (by decide)

theorem zmod11_simd_add (r₁ r₂ : PackedRandomness params11) :
    packReconstruct params11 {0, 1, 2}
        (fun i => packShare params11 r₁ ![3, 7] i + packShare params11 r₂ ![4, 6] i) =
      ![7, 2] := by
  rw [packReconstruct_add_packShare params11 r₁ r₂ ![3, 7] ![4, 6] (by decide)]
  decide

theorem zmod11_simd_mul (r₁ r₂ : PackedRandomness params11) :
    packReconstruct params11 Finset.univ
        (fun i => packShare params11 r₁ ![3, 7] i * packShare params11 r₂ ![4, 6] i) =
      ![1, 9] := by
  rw [packReconstruct_univ_mul_packShare_eq params11 (by decide) r₁ r₂ ![3, 7] ![4, 6]]
  funext j
  fin_cases j <;> decide

/-! ### Exact `1`-threshold privacy -/

theorem zmod11_privacy_party0 (secrets : Fin 2 → ZMod 11) :
    (PMF.uniformOfFintype (PackedRandomness params11)).map
        (fun r (i : ({0} : Finset (Fin 5))) => packShare params11 r secrets i) =
      PMF.uniformOfFintype (({0} : Finset (Fin 5)) → ZMod 11) :=
  uniformOfFintype_map_restrict_packShare params11 {0} (by decide) secrets

theorem zmod11_viewDist_party3_eq :
    viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {3} ![3, 7] =
      viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {3} ![0, 0] :=
  viewDist_packShare_eq params11 {3} (by decide) ![3, 7] ![0, 0]

/-! ### Negative witnesses in the ramp gap (`U = {0, 1}`) -/

private theorem zmod11_tail_eval (r : PackedRandomness params11) (x : ZMod 11) :
    (Shamir.Polynomial.tailPolynomial params11.paddingDim r).eval x = r ⟨0, by decide⟩ := by
  have hlt := Shamir.Polynomial.tailPolynomial_degree_lt (F := ZMod 11) params11.paddingDim r
  rw [show (params11.paddingDim : WithBot ℕ) = (1 : ℕ) from
    congrArg Nat.cast params11_paddingDim] at hlt
  have hdeg : (Shamir.Polynomial.tailPolynomial (F := ZMod 11) params11.paddingDim r).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp hlt
  have hc : (Shamir.Polynomial.tailPolynomial (F := ZMod 11) params11.paddingDim r).coeff 0 =
      r ⟨0, by decide⟩ :=
    Shamir.Polynomial.tailPolynomial_coeff params11.paddingDim r ⟨0, by decide⟩
  rw [_root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc, _root_.Polynomial.eval_C]

private theorem zmod11_packBasePoly_eq (s : Fin 2 → ZMod 11) :
    packBasePoly params11 s =
      _root_.Polynomial.C (s 0) + _root_.Polynomial.C (s 0 - s 1) * _root_.Polynomial.X := by
  let q : _root_.Polynomial (ZMod 11) :=
    _root_.Polynomial.C (s 0) + _root_.Polynomial.C (s 0 - s 1) * _root_.Polynomial.X
  have hdeg : q.degree < #(Finset.univ : Finset (Fin 2)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (_root_.Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact _root_.Polynomial.degree_C_le.trans_lt (by decide)
    · exact (_root_.Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
  have hval : (fun j : Fin 2 => q.eval (params11.secretPoint j)) = s := by
    ext j
    have h10 : (10 : ZMod 11) = -1 := by decide
    fin_cases j
    · simp [q, params11]
    · simp [q, params11, h10]
  classical
  have heq := _root_.Lagrange.eq_interpolate
    (params11.secretPoint_injective.injOn (s := (Finset.univ : Finset (Fin 2)))) hdeg
  rw [hval] at heq
  rw [packBasePoly]
  convert heq.symm

private theorem zmod11_packShare_0 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 0 = 2 * s 0 + 10 * s 1 + 2 * r ⟨0, by decide⟩ := by
  have hbase :
      (packBasePoly params11 s).eval (params11.partyPoint 0) = 2 * s 0 + 10 * s 1 := by
    rw [zmod11_packBasePoly_eq]
    have h10 : (10 : ZMod 11) = -1 := by decide
    have hpt0 : params11.partyPoint 0 = 1 := by decide
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_X, hpt0]
    rw [h10]
    ring
  have hvan : (vanishSecrets params11).eval (params11.partyPoint 0) = 2 := by
    rw [vanishSecrets, _root_.Polynomial.eval_prod, Fin.prod_univ_two]
    simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    have h0 : params11.secretPoint 0 = 0 := by decide
    have h1 : params11.secretPoint 1 = 10 := by decide
    have hp : params11.partyPoint 0 = 1 := by decide
    rw [h0, h1, hp]
    decide
  rw [packShare, packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hbase, hvan,
    zmod11_tail_eval]

private theorem zmod11_packShare_1 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 1 = 3 * s 0 + 9 * s 1 + 6 * r ⟨0, by decide⟩ := by
  have hbase :
      (packBasePoly params11 s).eval (params11.partyPoint 1) = 3 * s 0 + 9 * s 1 := by
    rw [zmod11_packBasePoly_eq]
    have h9 : (9 : ZMod 11) = -2 := by decide
    have hpt1 : params11.partyPoint 1 = 2 := by decide
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_X, hpt1]
    rw [h9]
    ring
  have hvan : (vanishSecrets params11).eval (params11.partyPoint 1) = 6 := by
    rw [vanishSecrets, _root_.Polynomial.eval_prod, Fin.prod_univ_two]
    simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    have h0 : params11.secretPoint 0 = 0 := by decide
    have h1 : params11.secretPoint 1 = 10 := by decide
    have hp : params11.partyPoint 1 = 2 := by decide
    rw [h0, h1, hp]
    decide
  rw [packShare, packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hbase, hvan,
    zmod11_tail_eval]

theorem zmod11_ramp_linear_invariant (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 1 - 3 * packShare params11 r s 0 = s 1 - 3 * s 0 := by
  rw [zmod11_packShare_0, zmod11_packShare_1]
  have h1 : (6 : ZMod 11) = 3 * 2 := by decide
  have h2 : (9 : ZMod 11) - 3 * 10 = 1 := by decide
  have h3 : (3 : ZMod 11) - 3 * 2 = -3 := by decide
  let r0 : ZMod 11 := r ⟨0, by decide⟩
  calc (3 * s 0 + 9 * s 1 + 6 * r0) - 3 * (2 * s 0 + 10 * s 1 + 2 * r0)
      = (3 - 3 * 2) * s 0 + (9 - 3 * 10) * s 1 + (6 - 3 * 2) * r0 := by ring
    _ = -3 * s 0 + 1 * s 1 + 0 * r0 := by rw [h1, h2, h3, sub_self]
    _ = s 1 - 3 * s 0 := by ring

theorem zmod11_ramp_gap_nonuniform (secrets : Fin 2 → ZMod 11) :
    (PMF.uniformOfFintype (PackedRandomness params11)).map
        (fun r (i : ({0, 1} : Finset (Fin 5))) => packShare params11 r secrets i) ≠
      PMF.uniformOfFintype (({0, 1} : Finset (Fin 5)) → ZMod 11) :=
  packShare_not_uniform_of_threshold_lt params11
    (by decide) (by decide) {0, 1} (by decide) secrets

theorem zmod11_ramp_gap_distinguishes :
    viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![0, 0] ≠
      viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![1, 0] := by
  intro heq
  let z : ({0, 1} : Finset (Fin 5)) → ZMod 11 := fun _ => 0
  have hz₀ : z ∈
      (viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![0, 0]).support := by
    rw [viewDistOf, PMF.mem_support_map_iff]
    refine ⟨0, by simp [PMF.mem_support_iff], ?_⟩
    have hzero : (![0, 0] : Fin 2 → ZMod 11) = 0 := by
      ext j
      fin_cases j <;> rfl
    ext i
    rw [hzero, packShare_zero]
  have hz₁ : z ∈
      (viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![1, 0]).support := by
    simpa [← heq] using hz₀
  rw [viewDistOf, PMF.mem_support_map_iff] at hz₁
  obtain ⟨r, _, hr⟩ := hz₁
  have h0 : packShare params11 r ![1, 0] 0 = 0 := congrFun hr ⟨0, by decide⟩
  have h1 : packShare params11 r ![1, 0] 1 = 0 := congrFun hr ⟨1, by decide⟩
  have hinv := zmod11_ramp_linear_invariant r ![1, 0]
  rw [h0, h1] at hinv
  revert hinv
  decide

theorem zmod11_ramp_gap_no_reconstruct :
    ¬ ∃ dec : (({0, 1} : Finset (Fin 5)) → ZMod 11) → (Fin 2 → ZMod 11),
        ∀ r s, dec (fun i => packShare params11 r s i) = s := by
  rintro ⟨dec, hdec⟩
  have h0 : (fun i : ({0, 1} : Finset (Fin 5)) => packShare params11 0 ![0, 0] i) =
      fun i : ({0, 1} : Finset (Fin 5)) => packShare params11 (fun _ => 6) ![1, 3] i := by
    ext ⟨i, hi⟩
    have hsub : i = 0 ∨ i = 1 := by
      decide +revert
    rcases hsub with rfl | rfl
    · rw [zmod11_packShare_0, zmod11_packShare_0]
      decide
    · rw [zmod11_packShare_1, zmod11_packShare_1]
      decide
  have hs := (hdec 0 ![0, 0]).symm.trans ((congrArg dec h0).trans (hdec (fun _ => 6) ![1, 3]))
  have h00 : (![0, 0] : Fin 2 → ZMod 11) 0 = (![1, 3] : Fin 2 → ZMod 11) 0 := congrFun hs 0
  revert h00
  decide

end CslibFrontierTests.Crypto.ShamirPacked
