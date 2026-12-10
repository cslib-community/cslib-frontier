/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.FRI.Soundness
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.NormNum.Prime
public import CslibFrontierTests.Crypto.MerkleTestHash
public import CslibFrontier.Crypto.Protocols.FRI.BatchProtocol
import Mathlib.Tactic.NormNum
import CslibFrontier.Foundations.Data.Hamming

/-!
# Concrete Nonvacuous Tests for Multi-Round, Batched, and Smooth FRI Protocols

Consolidated protocol, completeness, BCS-FRI ROM soundness, batched FRI, and smooth
`2^{sᵢ}`-to-1 folding tests over `ZMod 257`.
-/

section

-- Exports the concrete `ZMod 257` fixture and degree-4 root-count helper shared with
-- sibling FRI test modules (`FRIBatchSoundness.lean`, `DeepALI.lean`).

namespace CslibFrontierTests.Crypto.FRI

open scoped BigOperators NNReal ENNReal
open Polynomial
open Cslib Cslib.Code Cslib.OracleComp Cslib.Probability
open CslibFrontierTests.Crypto.MerkleTestHash
open Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI

/- ### Part 1: Concrete `ZMod 257` FRI Parameters & Folding Checks -/

public instance instPrime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

public theorem isPrimitiveRoot_four_eight : IsPrimitiveRoot (4 : ZMod 257) (2 ^ 3) := by
  refine IsPrimitiveRoot.mk (by decide : (4 : ZMod 257) ^ 8 = 1) ?_
  intro l hl
  have h8 : (4 : ZMod 257) ^ 8 = 1 := by decide
  have hmod : (4 : ZMod 257) ^ (l % 8) = 1 := by
    have hsplit : (4 : ZMod 257) ^ (8 * (l / 8)) * (4 : ZMod 257) ^ (l % 8) = 1 := by
      rw [← pow_add, Nat.div_add_mod]
      exact hl
    rw [pow_mul, h8, one_pow, one_mul] at hsplit
    exact hsplit
  have hlt : l % 8 < 8 := Nat.mod_lt l (by omega)
  have hr_zero : ∀ r : Fin 8, (4 : ZMod 257) ^ r.val = 1 → r.val = 0 := by
    intro r hr
    fin_cases r <;> first | rfl | exact absurd hr (by decide)
  exact Nat.dvd_of_mod_eq_zero (hr_zero ⟨l % 8, hlt⟩ hmod)

/-- Concrete 2-folding-round (`m = 2`, 3 total IOP rounds), depth-3 (`|L_0| = 8`), rate-`1/2`
(`kFinal = 1`, `dim 0 = 4`), `q = 6` batched-query FRI instance over `ZMod 257`. -/
@[expose] public def params257 : FRIParams (ZMod 257) where
  d := 3
  m := 2
  kFinal := 1
  q := 6
  g := 1
  ω := 4
  hm := by omega
  hkPos := by omega
  hkLe := by omega
  hg := one_ne_zero
  h2 := by decide
  hω := isPrimitiveRoot_four_eight

example : params257.dim 0 = 4 := rfl
example : params257.dim 1 = 2 := rfl
example : params257.dim 2 = 1 := rfl
example : params257.proofOracleQueries = 49 := rfl
example : params257.inputWordReads = 6 := rfl
example : params257.totalWordQueries = 55 := rfl

-- Concrete binary symbol encoding word-layout and round-trip evaluations.
example : encZMod (0 : ZMod 257) = [] := by decide
example : encZMod (42 : ZMod 257) = [false, true, false, true, false, true] := by decide

/-- Concrete degree-3 polynomial `5 + 3 X + 7 X^2 + 2 X^3 ∈ (ZMod 257)[X]`. -/
noncomputable def honestPoly : Polynomial (ZMod 257) :=
  C 5 + C 3 * X + C 7 * X ^ 2 + C 2 * X ^ 3

/-- Concrete degree-`< 4` Reed–Solomon codeword on `L_0` (`|L_0| = 8`). -/
@[expose] public def honestWord : OracleTable 3 (ZMod 257) :=
  fun idx =>
    let x := params257.eval 0 idx
    5 + 3 * x + 7 * x ^ 2 + 2 * x ^ 3

theorem honestPoly_eval (x : ZMod 257) :
    honestPoly.eval x = 5 + 3 * x + 7 * x ^ 2 + 2 * x ^ 3 := by
  simp only [honestPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]

public theorem poly_cubic_degree_lt (c0 c1 c2 c3 : ZMod 257) :
    (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3).degree < (4 : WithBot ℕ) := by
  have h0 : (C c0).degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt degree_C_le (by decide)
  have h1 : (C c1 * X).degree < (4 : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le degree_X_le) (by decide)
  have h2 : (C c2 * X ^ 2).degree < (4 : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_X_pow_le 2)) (by decide)
  have h3 : (C c3 * X ^ 3).degree < (4 : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le (degree_X_pow_le 3)) (by decide)
  have hadd : ∀ {p q : Polynomial (ZMod 257)},
      p.degree < (4 : WithBot ℕ) → q.degree < (4 : WithBot ℕ) →
      (p + q).degree < (4 : WithBot ℕ) :=
    fun hp hq => lt_of_le_of_lt (degree_add_le _ _) (max_lt hp hq)
  exact hadd (hadd (hadd h0 h1) h2) h3

theorem honestPoly_degree_lt : honestPoly.degree < (4 : WithBot ℕ) :=
  poly_cubic_degree_lt 5 3 7 2

public theorem honestWord_mem_initialCode : honestWord ∈ params257.initialCode := by
  refine mem_reedSolomon.mpr ⟨honestPoly, honestPoly_degree_lt, ?_⟩
  ext idx
  exact honestPoly_eval (params257.eval 0 idx)

public theorem honestWord_mem_proximityLang : honestWord ∈ params257.proximityLang 2 := by
  refine ⟨honestWord, honestWord_mem_initialCode, ?_⟩
  change hammingDist honestWord honestWord ≤ 2
  rw [hammingDist_self]
  omega

-- Concrete 2-to-1 coset folding preserves Reed–Solomon membership at half dimension.
example :
    fold2 params257.g params257.ω (N := 4) honestWord (11 : ZMod 257) ∈
      reedSolomon (cosetPoint (params257.g ^ 2) (params257.ω ^ 2) 4) 2 := by
  have hf0 : honestWord ∈ reedSolomon (cosetPoint params257.g params257.ω (2 * 4)) (2 * 2) := by
    have h := honestWord_mem_initialCode
    change honestWord ∈ reedSolomon (cosetEval 1 4 3 0) 4 at h
    simp only [cosetEval, pow_zero, pow_one] at h
    exact h
  exact fold2_mem_reedSolomon params257.hg params257.h2 (by omega : 0 < 4)
    params257.hω hf0 (11 : ZMod 257)

/- ### Part 2: Multi-Round `PublicCoinIOP` Execution, Completeness & BCS Composition -/

/-- Concrete challenge vector for the 3 rounds of `friIOP params257`. -/
@[expose] public def sampleChals : Fin 3 → FRIChal (ZMod 257) 3 6
  | ⟨0, _⟩ => ⟨11, fun a => ⟨(a.val + 1) % 8, Nat.mod_lt _ (by omega)⟩⟩
  | ⟨1, _⟩ => ⟨19, fun a => ⟨(a.val + 2) % 8, Nat.mod_lt _ (by omega)⟩⟩
  | ⟨2, _⟩ => ⟨23, fun a => ⟨(a.val + 1) % 8, Nat.mod_lt _ (by omega)⟩⟩

/-- A deterministic Merkle hash with sixteen-bit digests. -/
public abbrev idHash : List Bool → List Bool := polyHash

/-- Deterministic Fiat–Shamir oracle returning `sampleChals` by root-list length. -/
def constFRIFS (_ : OracleTable 3 (ZMod 257)) (rts : List (List Bool)) :
    FRIChal (ZMod 257) 3 6 :=
  sampleChals ⟨rts.length % 3, Nat.mod_lt _ (by omega)⟩

-- Concrete deterministic BCS verification of the honest FRI proof.
example :
    bcsVerify (friIOP params257) (fun _ => idHash) [] (encZMod (p := 257)) constFRIFS honestWord
      (bcsProve (friIOP params257) (fun _ => idHash) [] (encZMod (p := 257)) constFRIFS
        honestWord ()) = true :=
  friBCS_verify_prove_eq_true params257 (fun _ => idHash) [] length_polyHash (encZMod (p := 257))
    constFRIFS honestWord_mem_initialCode

/- ### Part 3: Far-from-Reed–Solomon Word & Concrete Rejection -/

/-- Non-codeword evaluating `X ^ 4` on `L_0` (taking alternating values `1, -1, 1, -1, ...`). -/
@[expose] public def farWord : OracleTable 3 (ZMod 257) :=
  fun idx => (params257.eval 0 idx) ^ 4

private theorem farWord_eq_neg_one_pow (idx : Fin 8) :
    farWord idx = (-1 : ZMod 257) ^ idx.val := by
  have h4 : (4 : ZMod 257) ^ 4 = -1 := by decide
  simp only [farWord, FRIParams.eval, cosetEval, cosetPoint, params257, pow_zero, pow_one, one_mul]
  rw [← pow_mul, mul_comm, pow_mul, h4]

private theorem card_filter_congr_decidable {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) :
    (@Finset.filter α p h₁ s).card = (@Finset.filter α p h₂ s).card :=
  congrArg (fun h => (@Finset.filter α p h s).card) (Subsingleton.elim h₁ h₂)

/-- `farWord` agrees with any degree-`< 4` codeword on at most `4` points of the `8`-point coset. -/
public theorem card_agree_farWord_le_four {c : OracleTable params257.d (ZMod 257)}
    (hc_rs : c ∈ params257.initialCode) {D' : Finset (Fin (2 ^ params257.d))}
    (hagree : ∀ s ∈ D', farWord s = c s) :
    D'.card ≤ 4 := by
  classical
  obtain ⟨p, hp_deg, hpeq⟩ := mem_reedSolomon.mp hc_rs
  let q : Polynomial (ZMod 257) := X ^ 4 - p
  have hp_lt : p.degree < (X ^ 4 : Polynomial (ZMod 257)).degree := by
    rw [degree_X_pow]
    exact hp_deg
  have hq_deg : q.degree = (4 : ℕ) := by
    dsimp only [q]
    rw [degree_sub_eq_left_of_degree_lt hp_lt, degree_X_pow]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hq_deg
    exact absurd hq_deg (by decide)
  have hq_natDeg : q.natDegree = 4 := natDegree_eq_of_degree_eq_some hq_deg
  have hα_inj : Function.Injective (params257.eval 0) :=
    cosetEval_injective params257.hg params257.hω (by omega)
  have himg_sub : D'.image (params257.eval 0) ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hroot : q.eval (params257.eval 0 j) = 0 := by
      have hcval : c j = p.eval (params257.eval 0 j) := (congrFun hpeq j).symm
      dsimp only [q]
      rw [eval_sub, eval_pow, eval_X, ← hcval]
      exact sub_eq_zero.mpr (hagree j hj)
    exact Multiset.mem_toFinset.mpr ((mem_roots hq_ne).mpr hroot)
  calc D'.card
      = (D'.image (params257.eval 0)).card := (Finset.card_image_of_injective D' hα_inj).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := card_roots' q
    _ = 4 := hq_natDeg

/-- `farWord` has Hamming distance at least `4` from every degree-`< 4` codeword, hence lies
outside `params257.proximityLang 2`. -/
public theorem farWord_not_mem_proximityLang : farWord ∉ params257.proximityLang 2 := by
  classical
  rintro ⟨c, hc_rs, hdist⟩
  let S_eq : Finset (Fin (2 ^ params257.d)) :=
    Finset.univ.filter (fun j : Fin (2 ^ params257.d) => farWord j = c j)
  have hS_le : S_eq.card ≤ 4 :=
    card_agree_farWord_le_four hc_rs fun j hj => (Finset.mem_filter.mp hj).2
  have hpart : S_eq.card + hammingDist farWord c = 8 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ params257.d)))) (fun j => farWord j = c j)
    have hcard : (Finset.univ : Finset (Fin (2 ^ params257.d))).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fin]
      rfl
    have hfilt : (Finset.univ.filter (fun j : Fin (2 ^ params257.d) => ¬farWord j = c j)).card =
        hammingDist farWord c :=
      card_filter_congr_decidable _ _ _ _
    rw [hcard, hfilt] at h
    exact h
  have hdist' : hammingDist farWord c ≤ 2 := hdist
  omega

private theorem fold2Fiber_same (y x z : ZMod 257) : fold2Fiber y y x z = y := by
  have h2 : (2 : ZMod 257) ≠ 0 := by decide
  simp only [fold2Fiber, sub_self, zero_div, mul_zero, add_zero]
  rw [← two_mul, mul_div_cancel_left₀ y h2]

/-- Concrete verifier rejection: the multi-round FRI verifier rejects `farWord` on `sampleChals`
(since folding `X ^ 4` twice yields the alternating word `(1, -1)` on `L_2`, which fails the
constant-polynomial Lagrange check at query index `1`). -/
public theorem farWord_iopVerify_eq_false :
    iopVerify (friIOP params257) farWord sampleChals
      (iopProverOracles (friIOP params257) farWord () sampleChals) = false := by
  by_contra hne
  have htrue :
      iopVerify (friIOP params257) farWord sampleChals
        (iopProverOracles (friIOP params257) farWord () sampleChals) = true :=
    Bool.eq_true_of_not_eq_false hne
  have hiff := (iopVerify_friIOP_eq_true_iff params257 farWord sampleChals
    (iopProverOracles (friIOP params257) farWord () sampleChals)).mp htrue
  have hfin := (hiff ⟨0, by decide⟩).2.2
  have hs : (sampleChals (Fin.last params257.m)).queryIdxs ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
  let zs : Fin 2 → ZMod 257 :=
    fun k => (prefixChallenges sampleChals (Fin.last 2) k).foldScalar
  have h1le : 1 ≤ params257.m := by decide
  have hw1 : ∀ (zs1 : Fin 1 → ZMod 257) (j : Fin (2 ^ (params257.d - 1))),
      friHonestWord params257 farWord 1 h1le zs1 j = (-1 : ZMod 257) ^ j.val := by
    intro zs1 j
    have hj : j.val < 4 := j.isLt
    change fold2Fiber (farWord ⟨j.val, by omega⟩) (farWord ⟨j.val + 4, by omega⟩) _ _ = _
    rw [farWord_eq_neg_one_pow ⟨j.val, by omega⟩, farWord_eq_neg_one_pow ⟨j.val + 4, by omega⟩]
    have hpow4 : (-1 : ZMod 257) ^ (j.val + 4) = (-1 : ZMod 257) ^ j.val := by
      rw [pow_add]
      norm_num
    rw [hpow4, fold2Fiber_same]
  have hw2 : ∀ j : Fin (2 ^ (params257.d - 2)),
      friHonestWord params257 farWord 2 le_rfl zs j = (-1 : ZMod 257) ^ j.val := by
    intro j
    have hj : j.val < 2 := j.isLt
    change fold2Fiber
        (friHonestWord params257 farWord 1 h1le (fun k => zs ⟨k.val, by omega⟩)
          ⟨j.val, by dsimp [params257]; omega⟩)
        (friHonestWord params257 farWord 1 h1le (fun k => zs ⟨k.val, by omega⟩)
          ⟨j.val + 2, by dsimp [params257]; omega⟩) _ _ = _
    rw [hw1 _ ⟨j.val, by dsimp [params257]; omega⟩,
      hw1 _ ⟨j.val + 2, by dsimp [params257]; omega⟩]
    have hpow2 : (-1 : ZMod 257) ^ (j.val + 2) = (-1 : ZMod 257) ^ j.val := by
      rw [pow_add]
      norm_num
    rw [hpow2, fold2Fiber_same]
  have hor0 : iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m)
      ⟨0, by decide⟩ = 1 := by
    change padOracle (i := 2) (friHonestWord params257 farWord 2 le_rfl zs) ⟨0, by decide⟩ = 1
    rw [padOracle_apply_of_lt _ _ (by decide : (0 : ℕ) < 2 ^ (params257.d - 2))]
    exact hw2 ⟨0, by decide⟩
  have hor1 : iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m)
      ⟨1, by decide⟩ = -1 := by
    change padOracle (i := 2) (friHonestWord params257 farWord 2 le_rfl zs) ⟨1, by decide⟩ = -1
    rw [padOracle_apply_of_lt _ _ (by decide : (1 : ℕ) < 2 ^ (params257.d - 2))]
    simpa only [pow_one] using hw2 ⟨1, by decide⟩
  have hlag :
      friFinalCodeword params257
        (iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m))
        ⟨1, by decide⟩ = 1 := by
    change ∑ t : Fin 1,
        iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m)
          ⟨t.val, by dsimp [params257]; omega⟩ *
        ∏ u ∈ Finset.univ.erase t,
          (params257.eval 2 ⟨1, by decide⟩ - params257.finalAnchorPoints u) /
          (params257.finalAnchorPoints t - params257.finalAnchorPoints u) = 1
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.erase_singleton,
      Finset.prod_empty, mul_one]
    exact hor0
  change iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m)
      (friFinalIdx params257 ⟨1, by decide⟩) =
    friFinalCodeword params257
      (iopProverOracles (friIOP params257) farWord () sampleChals (Fin.last params257.m))
      (friFinalFin params257 ⟨1, by decide⟩) at hfin
  have hfinIdx : friFinalIdx params257 ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
  have hfinFin : friFinalFin params257 ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
  rw [hfinIdx, hfinFin, hor1, hlag] at hfin
  exact absurd hfin (by decide)

/- ### Part 4: Unconditional Pigeonhole Unique-Decoding Line Gap for `params257` -/

/-- For any two distinct scalars `z₁ ≠ z₂` on a line `u₀ + z • u₁`, two codewords `v₁', v₂'`
agreeing with the line on a common index set `D'` linearly solve for codewords `v₀, v₁` agreeing
with `(u₀, u₁)` on `D'`. -/
private theorem solve_line_two_points {ι : Type*} {α : ι → ZMod 257} {k : ℕ}
    {u₀ u₁ v₁' v₂' : ι → ZMod 257} {z₁ z₂ : ZMod 257} (hne : z₁ ≠ z₂)
    (hv₁ : v₁' ∈ reedSolomon α k) (hv₂ : v₂' ∈ reedSolomon α k)
    {D' : Finset ι}
    (h1 : ∀ j ∈ D', (u₀ + z₁ • u₁) j = v₁' j)
    (h2 : ∀ j ∈ D', (u₀ + z₂ • u₁) j = v₂' j) :
    ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
      ∀ j ∈ D', u₀ j = v₀ j ∧ u₁ j = v₁ j := by
  let inv := (z₁ - z₂)⁻¹
  let v₁ : ι → ZMod 257 := inv • (v₁' - v₂')
  let v₀ : ι → ZMod 257 := v₁' - z₁ • v₁
  have hv₁_mem : v₁ ∈ reedSolomon α k :=
    (reedSolomon α k).smul_mem inv ((reedSolomon α k).sub_mem hv₁ hv₂)
  have hv₀_mem : v₀ ∈ reedSolomon α k :=
    (reedSolomon α k).sub_mem hv₁ ((reedSolomon α k).smul_mem z₁ hv₁_mem)
  refine ⟨v₀, hv₀_mem, v₁, hv₁_mem, fun j hj => ?_⟩
  have hsub_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have heq1 : u₀ j + z₁ * u₁ j = v₁' j := h1 j hj
  have heq2 : u₀ j + z₂ * u₁ j = v₂' j := h2 j hj
  have hdiff : (z₁ - z₂) * u₁ j = v₁' j - v₂' j := by
    calc (z₁ - z₂) * u₁ j
        = (u₀ j + z₁ * u₁ j) - (u₀ j + z₂ * u₁ j) := by ring
      _ = v₁' j - v₂' j := by rw [heq1, heq2]
  have hu₁ : u₁ j = v₁ j := by
    dsimp only [v₁, inv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← hdiff, inv_mul_cancel_left₀ hsub_ne]
  have hu₀ : u₀ j = v₀ j := by
    dsimp only [v₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hu₁, ← heq1]
    ring
  exact ⟨hu₀, hu₁⟩

/-- Unconditional unique-decoding line proximity gap for `params257` at radius `e = 2`:
round `0` has `e / 2 = 1` (solved by pigeonhole over the `4` coordinates since `4 < Z.card`), and
round `1` has `e / 4 = 0` (solved directly from any two distinct scalars in `Z`). -/
theorem uniqueLineGap_params257 : UniqueLineGapHypothesis params257 2 := by
  classical
  intro i u₀ u₁ Z hZ_gt hZ_close
  fin_cases i
  · -- Round 0: `N = 4`, radius `2 / 2 = 1`, `4 < Z.card`.
    have hZ_gt4 : 4 < Z.card := hZ_gt
    have hex_bad : ∀ z ∈ Z, ∃ j₀ : Fin 4, ∃ v ∈ params257.rsCode 1,
        ∀ j : Fin 4, j ≠ j₀ → (u₀ + z • u₁) j = v j := by
      intro z hz
      obtain ⟨v, hv_rs, hv_dist⟩ := hZ_close z hz
      let badSet : Finset (Fin 4) :=
        Finset.univ.filter (fun j : Fin 4 => (u₀ + z • u₁) j ≠ v j)
      have hbad_card : badSet.card ≤ 1 := by
        have hEq : badSet.card = hammingDist (u₀ + z • u₁) v :=
          card_filter_congr_decidable _ _ _ _
        have hle : hammingDist (u₀ + z • u₁) v ≤ 2 / 2 ^ (0 + 1) := hv_dist
        omega
      by_cases hemp : badSet = ∅
      · refine ⟨⟨0, by decide⟩, v, hv_rs, fun j _ => ?_⟩
        by_contra hne
        have hmem : j ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty j hmem
      · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
        refine ⟨j₀, v, hv_rs, fun j hj_ne => ?_⟩
        by_contra hne
        have hj_mem : j ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        have hpair : ({j₀, j} : Finset (Fin 4)) ⊆ badSet := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hj₀
          · exact hj_mem
        have h2le : 2 ≤ badSet.card := by
          have hpair_card : ({j₀, j} : Finset (Fin 4)).card = 2 :=
            Finset.card_pair hj_ne.symm
          exact hpair_card ▸ Finset.card_le_card hpair
        omega
    let badIdx : ZMod 257 → Fin 4 := fun z =>
      if hz : z ∈ Z then (hex_bad z hz).choose else ⟨0, by decide⟩
    have hlt_card : (Finset.univ : Finset (Fin 4)).card < Z.card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using hZ_gt4
    obtain ⟨z₁, hz₁, z₂, hz₂, hne, hsame⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
        (f := badIdx) (fun z _ => Finset.mem_univ _)
    let j₀ := badIdx z₁
    have hj1 : j₀ = (hex_bad z₁ hz₁).choose := by simp only [j₀, badIdx, hz₁, ↓reduceDIte]
    have hj2 : j₀ = (hex_bad z₂ hz₂).choose := by
      dsimp only [j₀]
      rw [hsame]
      simp only [badIdx, hz₂, ↓reduceDIte]
    obtain ⟨v₁', hv₁', hagree1⟩ := (hex_bad z₁ hz₁).choose_spec
    obtain ⟨v₂', hv₂', hagree2⟩ := (hex_bad z₂ hz₂).choose_spec
    let D' : Finset (Fin 4) := Finset.univ.erase j₀
    obtain ⟨v₀, hv₀, v₁, hv₁, hD'⟩ :=
      solve_line_two_points hne hv₁' hv₂' (D' := D')
        (fun j hj => hagree1 j (by rw [← hj1]; exact (Finset.mem_erase.mp hj).1))
        (fun j hj => hagree2 j (by rw [← hj2]; exact (Finset.mem_erase.mp hj).1))
    refine ⟨D', v₀, hv₀, v₁, hv₁, ?_, hD'⟩
    have hcard : D'.card = 3 := by
      simp only [D', Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin]
    change 4 - 1 ≤ D'.card
    omega
  · -- Round 1: `N = 2`, radius `2 / 4 = 0`, `2 < Z.card`.
    have hZ_gt2 : 2 < Z.card := hZ_gt
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
    obtain ⟨v₁', hv₁', hd₁⟩ := hZ_close z₁ hz₁
    obtain ⟨v₂', hv₂', hd₂⟩ := hZ_close z₂ hz₂
    have heq₁ : u₀ + z₁ • u₁ = v₁' := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hd₁)
    have heq₂ : u₀ + z₂ • u₁ = v₂' := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hd₂)
    obtain ⟨v₀, hv₀, v₁, hv₁, hD'⟩ :=
      solve_line_two_points hne hv₁' hv₂' (D' := Finset.univ)
        (fun j _ => congrFun heq₁ j) (fun j _ => congrFun heq₂ j)
    refine ⟨Finset.univ, v₀, hv₀, v₁, hv₁, ?_, hD'⟩
    simp only [Finset.card_univ, Fintype.card_fin]
    change 2 - 0 ≤ 2
    omega

/- ### Part 5: Unconditional Quantitative BCS-FRI ROM Soundness `< 1 / 3` & Cheating Prover -/

private theorem fri257_rbrError_eq :
    friRBRError params257 2 (2 ^ (params257.d - 1)) =
      ((15625 : ℝ≥0∞) / (262144 : ℝ≥0∞)) := by
  have hle_nn : (4 / 257 : ℝ≥0) ≤ 15625 / 262144 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hle : (4 : ℝ≥0∞) / 257 ≤ 15625 / 262144 := by
    simpa only [ENNReal.coe_div (by norm_num : (257 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (262144 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hle_nn
  have hpow : (((5 : ℝ≥0∞) / (8 : ℝ≥0∞)) ^ 6) = (15625 : ℝ≥0∞) / (262144 : ℝ≥0∞) := by
    have hnn : ((5 / 8 : ℝ≥0) ^ 6) = 15625 / 262144 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (262144 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
      congrArg ENNReal.ofNNReal hnn
  have hcard : (Fintype.card (ZMod 257) : ℝ≥0∞) = 257 := by
    simp only [ZMod.card, Nat.cast_ofNat]
  simp only [friRBRError, friSmoothRBRError, params257, hcard,
    (by norm_num : ((2 ^ (3 - 1) : ℕ) : ℝ≥0∞) = 4),
    (by norm_num : ((2 ^ 3 - 2 - 1 : ℕ) : ℝ≥0∞) = 5),
    (by norm_num : (2 : ℝ≥0∞) ^ 3 = 8), hpow]
  exact max_eq_right hle

private theorem card_friChal257 :
    (Fintype.card (FRIChal (ZMod 257) params257.d params257.q) : ℝ≥0∞) = 67371008 := by
  rw [card_friChal, ZMod.card]
  norm_num [params257]

private theorem fri257_universal_rhs_lt_one_third :
    ((2 + (params257.m + 1) : ℕ) : ℝ≥0∞) *
        (friRBRError params257 2 (2 ^ (params257.d - 1)) +
          ((2 + (params257.m + 1) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (FRIChal (ZMod 257) params257.d params257.q))) +
      ((1000 : ℕ) : ℝ≥0∞) *
        (((3 * 1000 + (params257.m + 1) * (2 + (params257.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ 32)) < 1 / 3 := by
  rw [fri257_rbrError_eq, card_friChal257]
  have hnn :
      (5 * (15625 / 262144 + 5 * (1 / 67371008)) +
        1000 * (3015 * (1 / 4294967296)) : ℝ≥0) < 1 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hcast := ENNReal.coe_lt_coe.mpr hnn
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by norm_num : (262144 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (67371008 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (4294967296 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0)] at hcast
  simpa only [params257,
    (by norm_num : ((2 + (2 + 1) : ℕ) : ℝ≥0∞) = 5),
    (by norm_num : ((1000 : ℕ) : ℝ≥0∞) = 1000),
    (by norm_num : ((3 * 1000 + (2 + 1) * (2 + (2 + 1)) : ℕ) : ℝ≥0∞) = 3015),
    (by norm_num : (2 : ℝ≥0∞) ^ 32 = 4294967296)] using hcast

/-- **Unconditional quantitative BCS-FRI ROM soundness (`< 1 / 3 < 1`)**: for every adaptive
prover `P` making at most `2` Fiat–Shamir queries and whole-game `1000` Merkle queries in the
soundness game over `ZMod 257` with digest length `σ = 32`, the adaptive soundness error against
`params257.proximityLang 2` is strictly less than `1 / 3`. The whole-game budget `1000` strictly
exceeds the `49 * (3 + 1) = 196` verifier Merkle hash queries required for depth-3 accepting-shaped
proofs, leaving `804` prover Merkle queries. -/
theorem fri257_romSoundness_lt_one_third
    (P : OracleComp (BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
      (OracleTable 3 (ZMod 257) × BCSProof 3 (ZMod 257)))
    (hFS : IsCostBounded bcsFSCost P 2)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friIOP params257) (encZMod (p := 257)) (params257.proximityLang 2) P)
        1000) :
    bcsSoundnessGame (friIOP params257) (encZMod (p := 257)) (params257.proximityLang 2) P 32
      true < 1 / 3 :=
  lt_of_le_of_lt
    (friBCS_romSoundness_bound_of_uniqueLineGap params257
      (by decide : 2 * 2 + params257.dim 0 ≤ 2 ^ params257.d)
      uniqueLineGap_params257 (leftInverse_decZMod_encZMod 257) 32 hFS hMT)
    fri257_universal_rhs_lt_one_third

/-- Default zero challenge used inside the explicit out-of-order cheating prover. -/
private def zeroChal257 : FRIChal (ZMod 257) 3 6 :=
  ⟨0, fun _ => ⟨0, by decide⟩⟩

/-- Explicit adaptive out-of-order cheating prover (`t_FS = 2`, `t_MT = 2`, `L_path = 3`) attempting
to forge a BCS-FRI proof for the far-from-Reed–Solomon word `farWord`. -/
def friCheater257 :
    OracleComp (BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
      (OracleTable 3 (ZMod 257) × BCSProof 3 (ZMod 257)) := do
  let d₀ ← query (spec := BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
    (.inl [false])
  let c₁ ← query (spec := BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
    (.inr (farWord, [d₀, d₀], [zeroChal257]))
  let c₀ ← query (spec := BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
    (.inr (farWord, [d₀], []))
  let sib ← query (spec := BCSROMSpec (OracleTable 3 (ZMod 257)) (FRIChal (ZMod 257) 3 6))
    (.inl [decide (c₀.foldScalar = c₁.foldScalar)])
  return (farWord,
    { roots := fun _ => d₀
      openings := List.replicate params257.proofOracleQueries ⟨0, [sib, sib, sib]⟩ })

theorem isCostBounded_FS_friCheater257 :
    IsCostBounded bcsFSCost friCheater257 2 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 2 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost)
        (Sum.inr (farWord, [d₀, d₀], [zeroChal257])) _ 1 fun (c₁ : FRIChal (ZMod 257) 3 6) =>
      IsCostBounded.liftBind (cost := bcsFSCost)
          (Sum.inr (farWord, [d₀], [])) _ 0 fun (c₀ : FRIChal (ZMod 257) 3 6) =>
        IsCostBounded.liftBind (cost := bcsFSCost)
            (Sum.inl [decide (c₀.foldScalar = c₁.foldScalar)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsFSCost) _ 0

theorem isCostBounded_MT_friCheater257 :
    IsCostBounded bcsMTCost friCheater257 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost)
        (Sum.inr (farWord, [d₀, d₀], [zeroChal257])) _ 1 fun (c₁ : FRIChal (ZMod 257) 3 6) =>
      IsCostBounded.liftBind (cost := bcsMTCost)
          (Sum.inr (farWord, [d₀], [])) _ 1 fun (c₀ : FRIChal (ZMod 257) 3 6) =>
        IsCostBounded.liftBind (cost := bcsMTCost)
            (Sum.inl [decide (c₀.foldScalar = c₁.foldScalar)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsMTCost) _ 0

theorem friCheater257_openings_le
    (x : OracleTable 3 (ZMod 257)) (prf : BCSProof 3 (ZMod 257))
    (hmem : (x, prf) ∈ friCheater257.support) :
    ∀ op ∈ prf.openings, op.path.length ≤ 3 := by
  simp only [friCheater257, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, c₁, c₀, sib, h⟩ := hmem
  cases h
  intro op hop
  rw [(List.mem_replicate.mp hop).2]
  simp only [List.length_cons, List.length_nil, le_refl]

-- Direct check of the FRI verifier's Merkle query budget on any proof in `friCheater257.support`.
example (x : OracleTable 3 (ZMod 257)) (prf : BCSProof 3 (ZMod 257))
    (hmem : (x, prf) ∈ friCheater257.support) :
    IsCostBounded bcsMTCost (bcsVerifyROM (friIOP params257) (encZMod (p := 257)) x prf)
      (params257.proofOracleQueries * (3 + 1)) :=
  isCostBounded_bcsMTCost_friVerifyROM params257 (encZMod (p := 257)) x prf
    (friCheater257_openings_le x prf hmem)

-- Direct witness that `fri257_romSoundness_lt_one_third` admits accepting-shaped proofs (49 depth-3
-- openings costing 196 verifier Merkle queries plus prover queries `2 + 196 = 198 ≤ 1000`).
example :
    bcsSoundnessGame (friIOP params257) (encZMod (p := 257)) (params257.proximityLang 2)
      friCheater257 32 true < 1 / 3 :=
  fri257_romSoundness_lt_one_third friCheater257 isCostBounded_FS_friCheater257
    ((isCostBounded_bcsMTCost_bcsSoundnessProg (friIOP params257) (encZMod (p := 257))
      (params257.proximityLang 2) isCostBounded_MT_friCheater257 fun x prf hmem =>
        isCostBounded_bcsMTCost_friVerifyROM params257 (encZMod (p := 257)) x prf
          (friCheater257_openings_le x prf hmem)).mono
      (by decide : 2 + params257.proofOracleQueries * (3 + 1) ≤ 1000))

private theorem fri257_cheater_rhs_lt_half :
    ((2 + (params257.m + 1) : ℕ) : ℝ≥0∞) *
        (friRBRError params257 2 (2 ^ (params257.d - 1)) +
          ((2 + (params257.m + 1) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (FRIChal (ZMod 257) params257.d params257.q))) +
      ((2 + params257.proofOracleQueries * (3 + 1) : ℕ) : ℝ≥0∞) *
        (((3 * (2 + params257.proofOracleQueries * (3 + 1)) +
            (params257.m + 1) * (2 + (params257.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ 20)) < 1 / 2 := by
  rw [fri257_rbrError_eq, card_friChal257]
  have hnn :
      (5 * (15625 / 262144 + 5 * (1 / 67371008)) + 198 * (609 * (1 / 1048576)) : ℝ≥0) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hcast := ENNReal.coe_lt_coe.mpr hnn
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by norm_num : (262144 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (67371008 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (1048576 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)] at hcast
  simpa only [params257, FRIParams.proofOracleQueries,
    (by norm_num : ((2 + (2 + 1) : ℕ) : ℝ≥0∞) = 5),
    (by norm_num : ((2 + (1 + 6 * (3 * 2 + 2)) * (3 + 1) : ℕ) : ℝ≥0∞) = 198),
    (by norm_num :
      ((3 * (2 + (1 + 6 * (3 * 2 + 2)) * (3 + 1)) + (2 + 1) * (2 + (2 + 1)) : ℕ) : ℝ≥0∞) = 609),
    (by norm_num : (2 : ℝ≥0∞) ^ 20 = 1048576)] using hcast

/-- End-to-end concrete adaptive BCS-FRI ROM soundness bound (`< 1 / 2 < 1`) for the explicit
out-of-order cheating prover `friCheater257` at digest length `σ = 20`, discharging both prover
and verifier Merkle query budgets via
`friBCS_romSoundness_bound_of_prover_verifier_of_weightedLineGap`. -/
theorem friCheater257_romSoundness_lt_half :
    bcsSoundnessGame (friIOP params257) (encZMod (p := 257)) (params257.proximityLang 2)
      friCheater257 20 true < 1 / 2 :=
  lt_of_le_of_lt
    (friBCS_romSoundness_bound_of_prover_verifier_of_weightedLineGap params257
      (weightedLineGapBound_of_uniqueLineGap params257
        (by decide : 2 * 2 + params257.dim 0 ≤ 2 ^ params257.d)
        uniqueLineGap_params257)
      (leftInverse_decZMod_encZMod 257) 20 isCostBounded_MT_friCheater257
      isCostBounded_FS_friCheater257 friCheater257_openings_le)
    fri257_cheater_rhs_lt_half

/- ### Part 5: Per-Round Shrinking Budgets, `friCommitGame`, and `iopInteractiveGame` -/

/-- Honest causal IOP prover for `honestWord` accepts with probability `1` (`PMF.pure true`) in
`iopInteractiveGame`. -/
theorem honestCausal257_interactiveGame_eq_pure_true :
    iopInteractiveGame (friIOP params257) honestWord
      (InteractiveIOPProver.ofCausal fun j prev =>
        (friIOP params257).proveRound j honestWord () prev) =
      PMF.pure true := by
  refine (iopInteractiveGame_ofCausal_eq (friIOP params257) honestWord _).trans ?_
  have hacc :
      (fun chals : Fin (params257.m + 1) → FRIChal (ZMod 257) params257.d params257.q =>
        iopVerify (friIOP params257) honestWord chals
          (fun j => (friIOP params257).proveRound j honestWord ()
            fun i => chals ⟨i.val, lt_trans i.isLt j.isLt⟩)) =
      Function.const _ true := by
    funext chals
    exact friIOP_complete params257 honestWord () honestWord_mem_initialCode chals
  rw [hacc, PMF.map_const]

private theorem sum_uniqueRoundEscape_257 :
    (∑ i : Fin params257.m,
      ((2 ^ (params257.d - (i.val + 1)) : ℕ) : ℝ≥0∞) /
        (Fintype.card (ZMod 257) : ℝ≥0∞)) = (6 : ℝ≥0∞) / 257 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [params257.sum_domainSize_succ]
  norm_num [ZMod.card, params257]

/-- Shrinking per-round unique-decoding commit-phase bound (`≤ 6 / 257 < 1 / 40`) on `farWord` via
`friCommitGame_le_of_weightedLineGapPerRound` and `weightedLineGapPerRound_of_uniqueLineGap`. -/
theorem fri257_commitGame_lt_one_40th
    (P : InteractiveIOPProver 3 (ZMod 257) (FRIChal (ZMod 257) 3 6)) :
    friCommitGame params257 (2 ^ params257.d - 2 - 1) farWord P true < 1 / 40 := by
  refine lt_of_le_of_lt
    (friCommitGame_le_of_weightedLineGapPerRound params257
      (weightedLineGapPerRound_of_uniqueLineGap params257
        (by decide : 2 * 2 + params257.dim 0 ≤ 2 ^ params257.d) uniqueLineGap_params257)
      farWord_not_mem_proximityLang P) ?_
  rw [sum_uniqueRoundEscape_257]
  have hlt : (6 / 257 : ℝ≥0) < 1 / 40 := by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  simpa only [ENNReal.coe_div (by norm_num : (257 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (40 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one] using
    ENNReal.coe_lt_coe.mpr hlt

/-- Summed interactive soundness (`< 1 / 11`, from `6 / 257 + (5 / 8) ^ 6 ≈ 0.08336 < 1 / 11`) for
any adaptive prover `P` on `farWord ∉ params257.proximityLang 2`. -/
theorem fri257_interactiveGame_lt_one_11th
    (P : InteractiveIOPProver 3 (ZMod 257) (FRIChal (ZMod 257) 3 6)) :
    iopInteractiveGame (friIOP params257) farWord P true < 1 / 11 := by
  refine lt_of_le_of_lt
    (friIOP_interactiveGame_le_of_weightedLineGapPerRound params257
      (weightedLineGapPerRound_of_uniqueLineGap params257
        (by decide : 2 * 2 + params257.dim 0 ≤ 2 ^ params257.d) uniqueLineGap_params257)
      farWord_not_mem_proximityLang P) ?_
  rw [friSumError, friSmoothSumError, sum_uniqueRoundEscape_257]
  simp only [params257]
  have hnn : (6 / 257 + (5 / 8) ^ 6 : ℝ≥0) < 1 / 11 := by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  have hcast := ENNReal.coe_lt_coe.mpr hnn
  simpa only [ENNReal.coe_add, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (257 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (11 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat, ENNReal.coe_one,
    (by norm_num : ((2 ^ 3 - 2 - 1 : ℕ) : ℝ≥0∞) = 5),
    (by norm_num : (2 : ℝ≥0∞) ^ 3 = 8)] using hcast

/-- Explicit causal cheating prover folding `farWord` honestly in each round, certified `< 1 / 11`
in `iopInteractiveGame`. -/
example :
    iopInteractiveGame (friIOP params257) farWord
      (InteractiveIOPProver.ofCausal fun j prev =>
        (friIOP params257).proveRound j farWord () prev) true < 1 / 11 :=
  fri257_interactiveGame_lt_one_11th _

end CslibFrontierTests.Crypto.FRI

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.FRIBatch

open scoped BigOperators
open Polynomial
open Cslib Cslib.Code Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI
open CslibFrontierTests.Crypto.FRI

/- ### Part 1: Shared `ZMod 257` Fixture, Generator Words & Schedule / Opening Checks -/

-- Exact committed-opening count (`49`) and direct-read / combined word-query budgets (`18`, `67`)
-- at batch size `t = 2` (`3` input words).
example : params257.proofOracleQueries = 49 := rfl
example : params257.batchInputWordReads 2 = 18 := rfl
example : params257.batchTotalWordQueries 2 = 67 := rfl

-- Challenge cardinality and definitional `equivProd` projections.
example : Fintype.card (FRIBatchChal (ZMod 257) 3 6 2) = 257 ^ 3 * (2 ^ 3) ^ 6 := by
  simpa only [ZMod.card] using card_friBatchChal (F := ZMod 257) 3 6 2

example (c : FRIBatchChal (ZMod 257) 3 6 2) :
    (FRIBatchChal.equivProd (ZMod 257) 3 6 2 c).1 = c.batchCoeffs ∧
      (FRIBatchChal.equivProd (ZMod 257) 3 6 2 c).2 = c.toFRIChal :=
  ⟨rfl, rfl⟩

-- Statement equivalence round-trip.
example (s : FRIBatchStmt (ZMod 257) 3 2) :
    (FRIBatchStmt.equivProd (ZMod 257) 3 2).symm (FRIBatchStmt.equivProd (ZMod 257) 3 2 s) = s :=
  rfl

/-- First generator degree-`< 4` codeword `1 + 4 X + 2 X^2` on `L_0`. -/
def termWord0 : OracleTable params257.d (ZMod 257) :=
  fun idx =>
    let x := params257.eval 0 idx
    1 + 4 * x + 2 * x ^ 2

/-- Second generator degree-`< 4` codeword `9 + 6 X^3` on `L_0`. -/
def termWord1 : OracleTable params257.d (ZMod 257) :=
  fun idx =>
    let x := params257.eval 0 idx
    9 + 6 * x ^ 3

theorem termWord0_mem_initialCode : termWord0 ∈ params257.initialCode := by
  refine mem_reedSolomon.mpr ⟨C 1 + C 4 * X + C 2 * X ^ 2 + C 0 * X ^ 3,
    poly_cubic_degree_lt 1 4 2 0, ?_⟩
  ext idx
  simp only [termWord0, eval_add, eval_mul, eval_pow, eval_C, eval_X, zero_mul, add_zero]

theorem termWord1_mem_initialCode : termWord1 ∈ params257.initialCode := by
  refine mem_reedSolomon.mpr ⟨C 9 + C 0 * X + C 0 * X ^ 2 + C 6 * X ^ 3,
    poly_cubic_degree_lt 9 0 0 6, ?_⟩
  ext idx
  simp only [termWord1, eval_add, eval_mul, eval_pow, eval_C, eval_X, zero_mul, add_zero]

/-- Concrete honest `3`-word affine batch statement `(honestWord, termWord0, termWord1)`. -/
def honestBatchStmt : FRIBatchStmt (ZMod 257) params257.d 2 where
  base := honestWord
  terms := ![termWord0, termWord1]

/-- Concrete honest homogeneous linear batch statement (`f₀⁽⁰⁾ = 0`). -/
def honestLinearStmt : FRIBatchStmt (ZMod 257) params257.d 2 :=
  FRIBatchStmt.linear ![termWord0, termWord1]

theorem honestBatchStmt_completeRel :
    params257.batchCompletenessRel 2 honestBatchStmt () := by
  refine ⟨honestWord_mem_initialCode, fun j => ?_⟩
  fin_cases j
  · exact termWord0_mem_initialCode
  · exact termWord1_mem_initialCode

theorem honestLinearStmt_completeRel :
    params257.batchCompletenessRel 2 honestLinearStmt () := by
  refine ⟨params257.initialCode.zero_mem, fun j => ?_⟩
  fin_cases j
  · exact termWord0_mem_initialCode
  · exact termWord1_mem_initialCode

theorem honestBatchStmt_mem_batchProximityLang :
    honestBatchStmt ∈ params257.batchProximityLang 2 2 :=
  params257.mem_batchProximityLang_of_batchCompletenessRel 2 honestBatchStmt_completeRel

/-- Combine a round-`0` batching vector `x : Fin 2 → ZMod 257` with the shared `3`-round single-word
challenge vector `sampleChals` so that `friTailChals (mkBatchChals x) = sampleChals` definitionally.
-/
def mkBatchChals (x : Fin 2 → ZMod 257) :
    Fin (params257.m + 2) → FRIBatchChal (ZMod 257) params257.d params257.q 2 :=
  Fin.cases
    ⟨x, 0, (sampleChals 0).queryIdxs⟩
    (fun j => ⟨![0, 0], (sampleChals j).foldScalar, (sampleChals j).queryIdxs⟩)

/-- Concrete `4`-round challenge vector with round-`0` batching scalars `![7, 13]` and tail
`sampleChals` (querying positions `1, 2, 3, 4, 5, 6` and leaving position `0` unscheduled). -/
def sampleBatchChals :
    Fin (params257.m + 2) → FRIBatchChal (ZMod 257) params257.d params257.q 2 :=
  mkBatchChals ![7, 13]

example (x : Fin 2 → ZMod 257) : friTailChals (mkBatchChals x) = sampleChals := rfl

example :
    ((friBatchIOP params257 2).queries honestBatchStmt sampleBatchChals).all
      (fun p => p.1 != 0) = true := by
  rw [List.all_eq_true]
  intro p hp
  exact bne_iff_ne.mpr (round_ne_zero_of_mem_friBatchQueries params257 2 sampleBatchChals hp)

/-- Perturbed batch statement modifying `base` at unscheduled position `0 : Fin 8`. -/
def perturbedBatchStmt : FRIBatchStmt (ZMod 257) params257.d 2 where
  base := fun s => if s = ⟨0, by decide⟩ then honestWord s + 1 else honestWord s
  terms := ![termWord0, termWord1]

theorem perturbedBatchStmt_ne_honestBatchStmt : perturbedBatchStmt ≠ honestBatchStmt := by
  intro h
  have h0 : perturbedBatchStmt.base ⟨0, by decide⟩ = honestBatchStmt.base ⟨0, by decide⟩ :=
    congrFun (congrArg FRIBatchStmt.base h) ⟨0, by decide⟩
  exact absurd h0 (by decide)

-- Input-query locality: `friBatchDecide` gives the same decision on `perturbedBatchStmt` and
-- `honestBatchStmt` because they agree at all `6` scheduled positions in `friBatchInputQueries`.
example (answers : List (ZMod 257)) :
    friBatchDecide params257 2 perturbedBatchStmt sampleBatchChals answers =
      friBatchDecide params257 2 honestBatchStmt sampleBatchChals answers := by
  refine friBatchDecide_congr_inputQueries params257 2 sampleBatchChals (fun s hs => ?_) answers
  have hs_ne : s ≠ ⟨0, by decide⟩ := by
    intro h0
    subst h0
    exact absurd hs (by decide)
  exact ⟨by simp only [perturbedBatchStmt, honestBatchStmt, hs_ne, ↓reduceIte], fun _ => rfl⟩

/- ### Part 2: Batched `PublicCoinIOP` Completeness, BCS Verification & ROM Composition -/

def constBatchFS (_ : FRIBatchStmt (ZMod 257) params257.d 2) (rts : List (List Bool)) :
    FRIBatchChal (ZMod 257) params257.d params257.q 2 :=
  sampleBatchChals ⟨rts.length % 4, Nat.mod_lt _ (by decide)⟩

-- Deterministic BCS verification of the honest batched FRI proof (sharing `idHash` from `FRI`).
example :
    bcsVerify (friBatchIOP params257 2) (fun _ => idHash) [] (encZMod (p := 257)) constBatchFS
      honestBatchStmt
      (bcsProve (friBatchIOP params257 2) (fun _ => idHash) [] (encZMod (p := 257)) constBatchFS
        honestBatchStmt ()) = true :=
  friBatchBCS_verify_prove_eq_true params257 2 (fun _ => idHash) []
    CslibFrontierTests.Crypto.MerkleTestHash.length_polyHash (encZMod (p := 257))
    constBatchFS honestBatchStmt_completeRel

/- ### Part 3: Nonvacuous False Tuples & Cheating-Prover Rejections -/

/-- Affine batch statement replacing the second generator word by `farWord`. -/
def badBatchStmt : FRIBatchStmt (ZMod 257) params257.d 2 where
  base := honestWord
  terms := ![termWord0, farWord]

/-- Linear batch statement `[honestWord, farWord]`. -/
def badLinearStmt : FRIBatchStmt (ZMod 257) params257.d 2 :=
  FRIBatchStmt.linear ![honestWord, farWord]

/-- `badBatchStmt` has correlated agreement on at most `4 < 6 = 8 - 2` points (by the shared
degree-`4` root-count lemma `card_agree_farWord_le_four`), so it lies outside
`params257.batchProximityLang 2 2`. -/
theorem badBatchStmt_not_mem_batchProximityLang :
    badBatchStmt ∉ params257.batchProximityLang 2 2 := by
  rintro ⟨D', hcard, _, _, v, hv, hagree⟩
  have hle : D'.card ≤ 4 := card_agree_farWord_le_four (hv 1) fun s hs => (hagree s hs).2 1
  change 2 ^ 3 - 2 ≤ D'.card at hcard
  omega

theorem badLinearStmt_not_mem_batchProximityLang :
    badLinearStmt ∉ params257.batchProximityLang 2 2 := by
  rintro ⟨D', hcard, _, _, v, hv, hagree⟩
  have hle : D'.card ≤ 4 := card_agree_farWord_le_four (hv 1) fun s hs => (hagree s hs).2 1
  change 2 ^ 3 - 2 ≤ D'.card at hcard
  omega

/-- `badBatchStmt` also lies outside the real-density language
`params257.batchCorrAgreeLang 2 (3 / 4)` via the ceiling `Set` equality (`⌈(3 / 4) * 8⌉₊ = 6`). -/
theorem badBatchStmt_not_mem_batchCorrAgreeLang :
    badBatchStmt ∉ params257.batchCorrAgreeLang 2 (3 / 4 : ℝ) := by
  rw [batchCorrAgreeLang_eq_batchProximityLang params257 2 (by norm_num)]
  have hceil : ⌈(3 / 4 : ℝ) * (2 ^ params257.d : ℝ)⌉₊ = 6 := by
    change ⌈(3 / 4 : ℝ) * (2 ^ 3 : ℝ)⌉₊ = 6
    norm_num
  rw [hceil]
  exact badBatchStmt_not_mem_batchProximityLang

-- Rejection 1 (delegated to `FRI.farWord_iopVerify_eq_false` with zero repeated folding proof):
-- folding `badLinearStmt` at batching vector `![0, 1]` evaluates `farWord` on `sampleChals`.
theorem badLinearStmt_iopVerify_eq_false :
    iopVerify (friBatchIOP params257 2) badLinearStmt (mkBatchChals ![0, 1])
      (iopProverOracles (friBatchIOP params257 2) badLinearStmt () (mkBatchChals ![0, 1])) =
      false := by
  rw [iopVerify_friBatchIOP_eq_iopVerify_friIOP]
  have hor_eq :
      (fun j => iopProverOracles (friBatchIOP params257 2) badLinearStmt () (mkBatchChals ![0, 1])
        j.succ) =
      iopProverOracles (friIOP params257)
        (badLinearStmt.eval (mkBatchChals ![0, 1] 0).batchCoeffs) ()
        (friTailChals (mkBatchChals ![0, 1])) := by
    funext j
    exact iopProverOracles_friBatchIOP_succ params257 2 badLinearStmt (mkBatchChals ![0, 1]) j
  have heval : badLinearStmt.eval (mkBatchChals ![0, 1] 0).batchCoeffs = farWord := by
    have h0 : (mkBatchChals ![0, 1] 0).batchCoeffs = ![0, 1] := rfl
    rw [h0]
    ext s
    simp only [FRIBatchStmt.eval_apply, badLinearStmt, FRIBatchStmt.linear, Fin.sum_univ_two]
    change 0 + (0 * honestWord s + 1 * farWord s) = farWord s
    simp only [zero_mul, one_mul, zero_add]
  rw [hor_eq, heval]
  exact farWord_iopVerify_eq_false

-- Rejection 2 (batched cheating-prover regression): a malicious prover who commits the valid
-- Reed–Solomon folded tables of `honestBatchStmt` (passing all folding checks and the final
-- Lagrange check) is rejected by the round-`1` affine batching check!
theorem badBatchStmt_cheatingProver_iopVerify_eq_false :
    iopVerify (friBatchIOP params257 2) badBatchStmt sampleBatchChals
      (iopProverOracles (friBatchIOP params257 2) honestBatchStmt () sampleBatchChals) = false := by
  by_contra hne
  have htrue :
      iopVerify (friBatchIOP params257 2) badBatchStmt sampleBatchChals
        (iopProverOracles (friBatchIOP params257 2) honestBatchStmt () sampleBatchChals) = true :=
    Bool.eq_true_of_not_eq_false hne
  have hbatch := ((iopVerify_friBatchIOP_eq_true_iff params257 2 badBatchStmt sampleBatchChals _).mp
    htrue ⟨0, by decide⟩).1
  have hs : (sampleBatchChals (Fin.last (params257.m + 1))).queryIdxs ⟨0, by decide⟩ =
      ⟨1, by decide⟩ := rfl
  rw [hs] at hbatch
  have hor : iopProverOracles (friBatchIOP params257 2) honestBatchStmt () sampleBatchChals
      (⟨0, Nat.zero_lt_succ params257.m⟩ : Fin (params257.m + 1)).succ ⟨1, by decide⟩ =
      honestBatchStmt.eval (sampleBatchChals 0).batchCoeffs ⟨1, by decide⟩ := by
    rw [iopProverOracles_friBatchIOP_succ]
    change padOracle (i := 0) (honestBatchStmt.eval (sampleBatchChals 0).batchCoeffs)
        ⟨1, by decide⟩ = _
    exact padOracle_apply_of_lt _ _ (by decide : (1 : ℕ) < 2 ^ (params257.d - 0))
  change iopProverOracles (friBatchIOP params257 2) honestBatchStmt () sampleBatchChals
      (⟨0, Nat.zero_lt_succ params257.m⟩ : Fin (params257.m + 1)).succ ⟨1, by decide⟩ =
    badBatchStmt.eval (sampleBatchChals 0).batchCoeffs ⟨1, by decide⟩ at hbatch
  rw [hor] at hbatch
  have h0 : (sampleBatchChals 0).batchCoeffs = ![7, 13] := rfl
  rw [h0] at hbatch
  have hdiff : honestBatchStmt.eval ![7, 13] ⟨1, by decide⟩ ≠
      badBatchStmt.eval ![7, 13] ⟨1, by decide⟩ := by
    simp only [FRIBatchStmt.eval, honestBatchStmt, badBatchStmt, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    decide
  exact hdiff hbatch

/- ### Part 4: `t = 0` Equivalence & Ceiling / Floor Exact-Threshold Rounding Bridges -/

-- Exercise `mem_batchProximityLang_zero_iff` on both a close word and a far word.
example : (⟨honestWord, Fin.elim0⟩ : FRIBatchStmt (ZMod 257) params257.d 0) ∈
    params257.batchProximityLang 0 2 := by
  rw [mem_batchProximityLang_zero_iff]
  exact honestWord_mem_proximityLang

example : (⟨farWord, Fin.elim0⟩ : FRIBatchStmt (ZMod 257) params257.d 0) ∉
    params257.batchProximityLang 0 2 := by
  rw [mem_batchProximityLang_zero_iff]
  exact farWord_not_mem_proximityLang

-- Exercise `batchCeilThreshold_bounds` on both dyadic (`α = 3 / 4`) and non-dyadic (`α = 5 / 7`)
-- densities.
example :
    let e := 2 ^ params257.d - ⌈(3 / 4 : ℝ) * (2 ^ params257.d : ℝ)⌉₊
    e = 2 ∧ e < 2 ^ params257.d ∧
      (((2 ^ params257.d - e - 1 : ℕ) : ℝ) / (2 ^ params257.d : ℝ)) < (3 / 4 : ℝ) ∧
      (e : ℝ) / (2 ^ params257.d : ℝ) ≤ 1 - (3 / 4 : ℝ) := by
  have h := batchCeilThreshold_bounds params257 (α := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have he : 2 ^ params257.d - ⌈(3 / 4 : ℝ) * (2 ^ params257.d : ℝ)⌉₊ = 2 := by
    change 2 ^ 3 - ⌈(3 / 4 : ℝ) * (2 ^ 3 : ℝ)⌉₊ = 2
    norm_num
  exact ⟨he, h.1, h.2.1, h.2.2⟩

example :
    let e := 2 ^ params257.d - ⌈(5 / 7 : ℝ) * (2 ^ params257.d : ℝ)⌉₊
    e < 2 ^ params257.d ∧
      (((2 ^ params257.d - e - 1 : ℕ) : ℝ) / (2 ^ params257.d : ℝ)) < (5 / 7 : ℝ) ∧
      (e : ℝ) / (2 ^ params257.d : ℝ) ≤ 1 - (5 / 7 : ℝ) :=
  batchCeilThreshold_bounds params257 (α := (5 / 7 : ℝ)) (by norm_num) (by norm_num)

-- Exercise `batchFloorThreshold_bounds` at the exact integer product boundary `n = 8, α = 5 / 8`
-- (`α * 8 = 5 ∈ ℤ`, so `B = 5`, `e = 2`, and `2 / 8 < 3 / 8 = 1 - 5 / 8` strictly), certifying that
-- every shared agreement set of `badBatchStmt` with `params257.initialCode` has density `≤ 5 / 8`.
example :
    (∀ (D' : Finset (Fin (2 ^ params257.d))) (v₀ : OracleTable params257.d (ZMod 257)),
      v₀ ∈ params257.initialCode →
      ∀ v : Fin 2 → OracleTable params257.d (ZMod 257),
        (∀ j, v j ∈ params257.initialCode) →
        (∀ s ∈ D', badBatchStmt.base s = v₀ s ∧ ∀ j, badBatchStmt.terms j s = v j s) →
        (D'.card : ℝ) / (2 ^ params257.d : ℝ) ≤ (5 / 8 : ℝ)) ∧
    ((2 ^ params257.d - 1 - ⌊(5 / 8 : ℝ) * (2 ^ params257.d : ℝ)⌋₊ : ℕ) : ℝ) /
      (2 ^ params257.d : ℝ) < 1 - (5 / 8 : ℝ) := by
  have h := batchFloorThreshold_bounds params257 2 badBatchStmt (α := (5 / 8 : ℝ))
    (by norm_num) (by norm_num)
  have he : 2 ^ params257.d - 1 - ⌊(5 / 8 : ℝ) * (2 ^ params257.d : ℝ)⌋₊ = 2 := by
    change 2 ^ 3 - 1 - ⌊(5 / 8 : ℝ) * (2 ^ 3 : ℝ)⌋₊ = 2
    norm_num
  refine ⟨h.1.mpr ?_, h.2.2.2.2⟩
  rw [he]
  exact badBatchStmt_not_mem_batchProximityLang

end CslibFrontierTests.Crypto.FRIBatch

end

section

namespace CslibFrontierTests.Crypto.FRISmooth

open scoped BigOperators
open Polynomial
open Cslib Cslib.Code Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI
open CslibFrontierTests.Crypto.FRI
open CslibFrontierTests.Crypto.MerkleTestHash

/- ### Part 1: Concrete `ZMod 257` Smooth Fixtures (`32`-Point Coset, `![2, 2]` & `![3, 1]`) -/

/-- `15` is a primitive `32`-nd (`2 ^ 5`-th) root of unity in `ZMod 257` (`15 ^ 16 = -1`). -/
public theorem isPrimitiveRoot_fifteen_32 : IsPrimitiveRoot (15 : ZMod 257) (2 ^ 5) := by
  refine IsPrimitiveRoot.mk (by decide : (15 : ZMod 257) ^ 32 = 1) ?_
  intro l hl
  have h32 : (15 : ZMod 257) ^ 32 = 1 := by decide
  have hmod : (15 : ZMod 257) ^ (l % 32) = 1 := by
    have hsplit : (15 : ZMod 257) ^ (32 * (l / 32)) * (15 : ZMod 257) ^ (l % 32) = 1 := by
      rw [← pow_add, Nat.div_add_mod]
      exact hl
    rw [pow_mul, h32, one_pow, one_mul] at hsplit
    exact hsplit
  have hlt : l % 32 < 32 := Nat.mod_lt l (by omega)
  have hr_zero : ∀ r : Fin 32, (15 : ZMod 257) ^ r.val = 1 → r.val = 0 := by
    intro r hr
    fin_cases r <;> first | rfl | exact absurd hr (by decide)
  exact Nat.dvd_of_mod_eq_zero (hr_zero ⟨l % 32, hlt⟩ hmod)

/-- Shared builder for 2-round smooth FRI instances on the `32`-point coset `⟨15⟩ ⊆ (ZMod 257)ˣ`
(`d = 5`, `m = 2`, `totalLog = 4`, `kFinal = 1`, `q = 6`). -/
public abbrev mkParams257Smooth (stepLog : Fin 2 → ℕ) (hstepPos : ∀ i : Fin 2, 1 ≤ stepLog i)
    (htot : friCumLog stepLog 2 = 4) : FRISmoothParams (ZMod 257) where
  d := 5
  m := 2
  stepLog := stepLog
  kFinal := 1
  q := 6
  g := 1
  ω := 15
  hstepPos := hstepPos
  htotal := by omega
  hkPos := by omega
  hkLe := by rw [htot]; decide
  hg := one_ne_zero
  h2 := by decide
  hω := isPrimitiveRoot_fifteen_32

/-- Pure 4-to-1 smooth FRI parameters over `ZMod 257`: `|L_0| = 32 → 8 → 2`, `dim: 16 → 4 → 1`,
`stepLog = ![2, 2]`, `kFinal = 1`, `q = 6`. -/
@[expose] public def params257Fold4x4 : FRISmoothParams (ZMod 257) :=
  mkParams257Smooth ![2, 2] (fun i => by fin_cases i <;> decide) rfl

/-- Mixed 8-to-1 then 2-to-1 smooth FRI parameters over `ZMod 257`: `|L_0| = 32 → 4 → 2`,
`dim: 16 → 2 → 1`, `stepLog = ![3, 1]`, `kFinal = 1`, `q = 6`. -/
@[expose] public def params257Fold8x2 : FRISmoothParams (ZMod 257) :=
  mkParams257Smooth ![3, 1] (fun i => by fin_cases i <;> decide) rfl

-- Schedule, domain-size, dimension, query-count, telescoping, and round-0 maximality checks.
example : params257Fold4x4.totalLog = 4 := rfl
example : params257Fold4x4.domainSize 0 = 32 := rfl
example : params257Fold4x4.domainSize 1 = 8 := rfl
example : params257Fold4x4.domainSize 2 = 2 := rfl
example : params257Fold4x4.dim 0 = 16 := rfl
example : params257Fold4x4.dim 1 = 4 := rfl
example : params257Fold4x4.dim 2 = 1 := rfl
example : params257Fold4x4.aritySum = 8 := by decide
example : params257Fold4x4.proofOracleQueries = 73 := by decide
example : params257Fold4x4.totalWordQueries = 79 := by decide
example : params257Fold4x4.batchTotalWordQueries 2 = 91 := by decide
example : params257Fold4x4.firstStepLog = 2 := rfl

example : params257Fold8x2.totalLog = 4 := rfl
example : params257Fold8x2.domainSize 0 = 32 := rfl
example : params257Fold8x2.domainSize 1 = 4 := rfl
example : params257Fold8x2.domainSize 2 = 2 := rfl
example : params257Fold8x2.dim 0 = 16 := rfl
example : params257Fold8x2.dim 1 = 2 := rfl
example : params257Fold8x2.dim 2 = 1 := rfl
example : params257Fold8x2.aritySum = 10 := by decide
example : params257Fold8x2.proofOracleQueries = 85 := by decide
example : params257Fold8x2.totalWordQueries = 91 := by decide
example : params257Fold8x2.batchTotalWordQueries 2 = 103 := by decide
example : params257Fold8x2.firstStepLog = 3 := rfl

/- ### Part 2: Honest Codewords, Smooth IOP & BCS Completeness for `![2, 2]` and `![3, 1]` -/

/-- Concrete degree-`< 16` polynomial `3 + 5 X + 2 X^7 + 9 X^15 ∈ (ZMod 257)[X]`. -/
noncomputable def honestPoly32 : Polynomial (ZMod 257) :=
  C 3 + C 5 * X + C 2 * X ^ 7 + C 9 * X ^ 15

/-- Concrete degree-`< 16` codeword on the `32`-point coset `⟨15⟩ ⊆ (ZMod 257)ˣ`. -/
@[expose] public def honestWord32 : OracleTable 5 (ZMod 257) :=
  fun idx =>
    let x := cosetEval (1 : ZMod 257) 15 5 0 idx
    3 + 5 * x + 2 * x ^ 7 + 9 * x ^ 15

/-- Second degree-`< 16` codeword `7 + 4 X^3 + 6 X^11` on the `32`-point coset. -/
@[expose] public def termWord32_0 : OracleTable 5 (ZMod 257) :=
  fun idx =>
    let x := cosetEval (1 : ZMod 257) 15 5 0 idx
    7 + 4 * x ^ 3 + 6 * x ^ 11

/-- Third degree-`< 16` codeword `2 + 11 X^5 + 8 X^13` on the `32`-point coset. -/
@[expose] public def termWord32_1 : OracleTable 5 (ZMod 257) :=
  fun idx =>
    let x := cosetEval (1 : ZMod 257) 15 5 0 idx
    2 + 11 * x ^ 5 + 8 * x ^ 13

private theorem degree_C_mul_X_pow_lt16 (c : ZMod 257) {k : ℕ} (hk : k < 16) :
    (C c * X ^ k).degree < (16 : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_mul_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add degree_C_le (degree_X_pow_le k)) ?_
  rw [zero_add]
  exact_mod_cast hk

public theorem honestWord32_mem_initialCode_4x4 : honestWord32 ∈ params257Fold4x4.initialCode := by
  have hdeg : honestPoly32.degree < (16 : WithBot ℕ) := by
    have h0 : (C (3 : ZMod 257)).degree < (16 : WithBot ℕ) :=
      lt_of_le_of_lt degree_C_le (by decide)
    have h1 : (C (5 : ZMod 257) * X).degree < (16 : WithBot ℕ) := by
      simpa only [pow_one] using degree_C_mul_X_pow_lt16 5 (k := 1) (by omega)
    have h2 := degree_C_mul_X_pow_lt16 2 (k := 7) (by omega)
    have h3 := degree_C_mul_X_pow_lt16 9 (k := 15) (by omega)
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt h0 h1)) h2)) h3)
  refine mem_reedSolomon.mpr ⟨honestPoly32, hdeg, ?_⟩
  ext idx
  simp only [honestWord32, honestPoly32, FRISmoothParams.eval, friCumLog_zero, params257Fold4x4,
    eval_add, eval_mul, eval_pow, eval_C, eval_X]

public theorem honestWord32_mem_initialCode_8x2 : honestWord32 ∈ params257Fold8x2.initialCode :=
  honestWord32_mem_initialCode_4x4

public theorem termWord32_0_mem_initialCode : termWord32_0 ∈ params257Fold4x4.initialCode := by
  let p : Polynomial (ZMod 257) := C 7 + C 4 * X ^ 3 + C 6 * X ^ 11
  have hdeg : p.degree < (16 : WithBot ℕ) := by
    have h0 : (C (7 : ZMod 257)).degree < (16 : WithBot ℕ) :=
      lt_of_le_of_lt degree_C_le (by decide)
    have h1 := degree_C_mul_X_pow_lt16 4 (k := 3) (by omega)
    have h2 := degree_C_mul_X_pow_lt16 6 (k := 11) (by omega)
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt h0 h1)) h2)
  refine mem_reedSolomon.mpr ⟨p, hdeg, ?_⟩
  ext idx
  simp only [termWord32_0, p, FRISmoothParams.eval, friCumLog_zero, params257Fold4x4, eval_add,
    eval_mul, eval_pow, eval_C, eval_X]

public theorem termWord32_1_mem_initialCode : termWord32_1 ∈ params257Fold4x4.initialCode := by
  let p : Polynomial (ZMod 257) := C 2 + C 11 * X ^ 5 + C 8 * X ^ 13
  have hdeg : p.degree < (16 : WithBot ℕ) := by
    have h0 : (C (2 : ZMod 257)).degree < (16 : WithBot ℕ) :=
      lt_of_le_of_lt degree_C_le (by decide)
    have h1 := degree_C_mul_X_pow_lt16 11 (k := 5) (by omega)
    have h2 := degree_C_mul_X_pow_lt16 8 (k := 13) (by omega)
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt h0 h1)) h2)
  refine mem_reedSolomon.mpr ⟨p, hdeg, ?_⟩
  ext idx
  simp only [termWord32_1, p, FRISmoothParams.eval, friCumLog_zero, params257Fold4x4, eval_add,
    eval_mul, eval_pow, eval_C, eval_X]

/-- Concrete 3-round challenge vector on the `32`-point coset (`q = 6`, querying indices
`1, 2, 3, 4, 5, 6` and leaving index `0` unscheduled). -/
@[expose] public def sampleChals32 : Fin 3 → FRIChal (ZMod 257) 5 6
  | ⟨0, _⟩ => ⟨11, fun a => ⟨a.val + 1, by omega⟩⟩
  | ⟨1, _⟩ => ⟨19, fun a => ⟨a.val + 1, by omega⟩⟩
  | ⟨2, _⟩ => ⟨23, fun a => ⟨a.val + 1, by omega⟩⟩

example (answers : List (ZMod 257)) :
    friSmoothDecide params257Fold4x4
        (fun s => if s = ⟨0, by decide⟩ then honestWord32 s + 1 else honestWord32 s)
        sampleChals32 answers =
      friSmoothDecide params257Fold4x4 honestWord32 sampleChals32 answers := by
  refine friSmoothDecide_congr_inputQueries params257Fold4x4 sampleChals32 (fun s hs => ?_) answers
  have hs_ne : s ≠ ⟨0, by decide⟩ := by
    intro h0
    subst h0
    exact absurd hs (by decide)
  simp only [hs_ne, ↓reduceIte]

private def constSmoothFS (_ : OracleTable 5 (ZMod 257)) (rts : List (List Bool)) :
    FRIChal (ZMod 257) 5 6 :=
  sampleChals32 ⟨rts.length % 3, Nat.mod_lt _ (by omega)⟩

-- Deterministic BCS and two-channel BCS ROM completeness + Merkle cost for both schedules.
example :
    bcsVerify (friSmoothIOP params257Fold4x4) (fun _ => idHash) [] (encZMod (p := 257))
      constSmoothFS honestWord32
      (bcsProve (friSmoothIOP params257Fold4x4) (fun _ => idHash) [] (encZMod (p := 257))
        constSmoothFS honestWord32 ()) = true :=
  friSmoothBCS_verify_prove_eq_true params257Fold4x4 (fun _ => idHash) [] length_polyHash
    (encZMod (p := 257)) constSmoothFS honestWord32_mem_initialCode_4x4

example (prf : BCSProof 3 (ZMod 257)) (hops : ∀ op ∈ prf.openings, op.path.length ≤ 5) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM (friSmoothIOP params257Fold4x4) (encZMod (p := 257)) honestWord32 prf)
      (params257Fold4x4.proofOracleQueries * 6) :=
  isCostBounded_bcsMTCost_friSmoothVerifyROM params257Fold4x4 (encZMod (p := 257)) honestWord32 prf
    hops

/- ### Part 3: Far-from-Reed–Solomon Word (`X ^ 16`) & Rejection on `![2, 2]` and `![3, 1]` -/

/-- Non-codeword evaluating `X ^ 16` on the `32`-point coset `⟨15⟩` (alternating `1, -1, …`). -/
@[expose] public def farWord32 : OracleTable 5 (ZMod 257) :=
  fun idx => (cosetEval (1 : ZMod 257) 15 5 0 idx) ^ 16

private theorem farWord32_eq_neg_one_pow (idx : Fin 32) :
    farWord32 idx = (-1 : ZMod 257) ^ idx.val := by
  have h16 : (15 : ZMod 257) ^ 16 = -1 := by decide
  simp only [farWord32, cosetEval, cosetPoint, pow_zero, pow_one, one_mul]
  rw [← pow_mul, mul_comm, pow_mul, h16]

/-- `farWord32` agrees with any degree-`< 16` codeword on at most `16` points of the `32`-point
coset (reusing `Cslib.Code.card_filter_eval_eq_eval_le`). -/
public theorem card_agree_farWord32_le_16 {c : OracleTable 5 (ZMod 257)}
    (hc_rs : c ∈ params257Fold4x4.initialCode) {D' : Finset (Fin 32)}
    (hagree : ∀ s ∈ D', farWord32 s = c s) :
    D'.card ≤ 16 := by
  classical
  obtain ⟨p, hp_deg, hpeq⟩ := mem_reedSolomon.mp hc_rs
  have hP_natDeg : (X ^ 16 : Polynomial (ZMod 257)).natDegree ≤ 16 := (natDegree_X_pow 16).le
  have hQ_natDeg : p.natDegree ≤ 16 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact le_of_lt ((natDegree_lt_iff_degree_lt hp0).mpr hp_deg)
  have hne : (X ^ 16 : Polynomial (ZMod 257)) ≠ p := by
    intro heq
    rw [← heq, degree_X_pow] at hp_deg
    exact absurd hp_deg (by decide)
  have hα_inj : Function.Injective (params257Fold4x4.eval 0) :=
    cosetEval_injective params257Fold4x4.hg params257Fold4x4.hω
      (params257Fold4x4.cumLog_le_d (by omega))
  have hsub : D' ⊆ Finset.univ.filter (fun s : Fin 32 =>
      (X ^ 16 : Polynomial (ZMod 257)).eval (params257Fold4x4.eval 0 s) =
        p.eval (params257Fold4x4.eval 0 s)) := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    rw [eval_pow, eval_X, congrFun hpeq s]
    exact hagree s hs
  exact (Finset.card_le_card hsub).trans
    (card_filter_eval_eq_eval_le hα_inj hP_natDeg hQ_natDeg hne)

/-- `farWord32` has Hamming distance at least `16 > 7` from every degree-`< 16` codeword. -/
public theorem farWord32_not_mem_proximityLang_4x4 :
    farWord32 ∉ params257Fold4x4.proximityLang 7 := by
  rintro ⟨c, hc_rs, hdist⟩
  let c' : OracleTable 5 (ZMod 257) := c
  have hS_le : (Finset.univ.filter fun s : Fin (2 ^ 5) => farWord32 s = c' s).card ≤ 16 :=
    card_agree_farWord32_le_16 hc_rs fun s hs => (Finset.mem_filter.mp hs).2
  have htot := card_filter_eq_add_hammingDist farWord32 c'
  rw [Fintype.card_fin] at htot
  have hdist' : hammingDist farWord32 c' ≤ 7 := hdist
  omega

public theorem farWord32_not_mem_proximityLang_8x2 :
    farWord32 ∉ params257Fold8x2.proximityLang 7 :=
  farWord32_not_mem_proximityLang_4x4

private theorem foldFiber_const {g ω : ZMod 257} {a N : ℕ} (hg : g ≠ 0)
    (ha : (a : ZMod 257) ≠ 0) (hN : 0 < N) (hω : IsPrimitiveRoot ω (a * N))
    (y : ZMod 257) (j : Fin N) (z : ZMod 257) :
    foldFiber g ω (fun _ : Fin a => y) j z = y := by
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    exact ha (by simp)
  have heval := foldWord_eval hg ha hN hω (C y) z j
  simp only [eval_C] at heval
  rw [foldWord_apply_eq_foldFiber] at heval
  rw [heval, eval_foldPoly]
  have hcomp : ∀ r : Fin a, (polyComp a (C y) r).eval (cosetPoint (g ^ a) (ω ^ a) N j) =
      if r = ⟨0, ha_pos⟩ then y else 0 := by
    intro r
    have hpoly : polyComp a (C y) r = if r = ⟨0, ha_pos⟩ then C y else 0 := by
      ext n
      rw [coeff_polyComp ha_pos]
      split_ifs with hr
      · subst hr
        by_cases hn : n = 0
        · subst hn; simp
        · have hne : a * n + 0 ≠ 0 := by
            have : 0 < a * n := Nat.mul_pos ha_pos (Nat.pos_of_ne_zero hn)
            omega
          simp only [coeff_C, hne, hn, ↓reduceIte]
      · have hr0 : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        have hne : a * n + r.val ≠ 0 := by omega
        simp only [coeff_C, hne, ↓reduceIte, coeff_zero]
    rw [hpoly]
    split_ifs <;> simp
  simp only [hcomp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    pow_zero, one_mul]

private theorem farWord32_smooth_reject (stepLog : Fin 2 → ℕ)
    (hstepPos : ∀ i : Fin 2, 1 ≤ stepLog i) (htot : friCumLog stepLog 2 = 4)
    (heven1 : Even (2 ^ (5 - friCumLog stepLog 1)))
    (chals : Fin 3 → FRIChal (ZMod 257) 5 6)
    (hodd : ∃ a : Fin 6, ((chals (Fin.last 2)).queryIdxs a).val % 2 = 1) :
    let params := mkParams257Smooth stepLog hstepPos htot
    iopVerify (friSmoothIOP params) farWord32 chals
      (iopProverOracles (friSmoothIOP params) farWord32 () chals) = false := by
  intro params
  obtain ⟨a, ha_odd⟩ := hodd
  by_contra hne
  have htrue := Bool.eq_true_of_not_eq_false hne
  have hfin := ((iopVerify_friSmoothIOP_eq_true_iff params farWord32 chals _).mp htrue a).2.2
  let zs : Fin 2 → ZMod 257 :=
    fun k => (prefixChallenges chals (Fin.last 2) k).foldScalar
  have h1le : 1 ≤ params.m := by change 1 ≤ 2; omega
  have h0m : 0 < params.m := by change 0 < 2; omega
  have h1m : 1 < params.m := by change 1 < 2; omega
  have hw1 : ∀ (zs1 : Fin 1 → ZMod 257) (j : Fin (2 ^ (5 - params.cumLog 1))),
      friSmoothHonestWord params farWord32 1 h1le zs1 j = (-1 : ZMod 257) ^ j.val := by
    intro zs1 j
    rw [friSmoothHonestWord_succ_apply]
    have hsplit : 2 ^ (5 - params.cumLog 0) =
        params.arity ⟨0, h0m⟩ * 2 ^ (5 - params.cumLog 1) :=
      params.domainSize_eq_arity_mul_succ ⟨0, h0m⟩
    have hω0 : IsPrimitiveRoot ((15 : ZMod 257) ^ (2 ^ params.cumLog 0))
        (params.arity ⟨0, h0m⟩ * 2 ^ (5 - params.cumLog 1)) := by
      simpa only [← hsplit] using
        isPrimitiveRoot_pow_two_pow params.hω (params.cumLog_le_d (by omega))
    have hfib :
        (fun t : Fin (params.arity ⟨0, h0m⟩) =>
          friSmoothHonestWord params farWord32 0 (by omega) (fun k => zs1 k.castSucc)
            ⟨j.val + t.val * 2 ^ (5 - params.cumLog 1),
              lt_of_lt_of_eq (fiberIdx j t).isLt hsplit.symm⟩) =
        fun _ => (-1 : ZMod 257) ^ j.val := by
      funext t
      change farWord32 ⟨j.val + t.val * 2 ^ (5 - params.cumLog 1), _⟩ = (-1 : ZMod 257) ^ j.val
      rw [farWord32_eq_neg_one_pow]
      rcases heven1 with ⟨k, hk2⟩
      have h2t : t.val * 2 ^ (5 - params.cumLog 1) = 2 * (t.val * k) := by
        change t.val * 2 ^ (5 - friCumLog stepLog 1) = _
        rw [hk2]
        ring
      change (-1 : ZMod 257) ^ (j.val + t.val * 2 ^ (5 - params.cumLog 1)) = _
      rw [pow_add, h2t, pow_mul]
      norm_num
    rw [hfib, foldFiber_const (pow_ne_zero _ one_ne_zero)
      (params.arity_cast_ne_zero ⟨0, h0m⟩) (Nat.pow_pos (by omega)) hω0]
  have hw2 : ∀ j : Fin (2 ^ (5 - params.cumLog 2)),
      friSmoothHonestWord params farWord32 2 le_rfl zs j = (-1 : ZMod 257) ^ j.val := by
    intro j
    rw [friSmoothHonestWord_succ_apply]
    have hsplit : 2 ^ (5 - params.cumLog 1) =
        params.arity ⟨1, h1m⟩ * 2 ^ (5 - params.cumLog 2) :=
      params.domainSize_eq_arity_mul_succ ⟨1, h1m⟩
    have hω1 : IsPrimitiveRoot ((15 : ZMod 257) ^ (2 ^ params.cumLog 1))
        (params.arity ⟨1, h1m⟩ * 2 ^ (5 - params.cumLog 2)) := by
      simpa only [← hsplit] using
        isPrimitiveRoot_pow_two_pow params.hω (params.cumLog_le_d (by omega))
    have hdom2 : 2 ^ (5 - params.cumLog 2) = 2 := by
      change 2 ^ (5 - friCumLog stepLog 2) = 2
      rw [htot]
      rfl
    have hfib :
        (fun t : Fin (params.arity ⟨1, h1m⟩) =>
          friSmoothHonestWord params farWord32 1 h1le (fun k => zs k.castSucc)
            ⟨j.val + t.val * 2 ^ (5 - params.cumLog 2),
              lt_of_lt_of_eq (fiberIdx j t).isLt hsplit.symm⟩) =
        fun _ => (-1 : ZMod 257) ^ j.val := by
      funext t
      rw [hw1]
      have h2t : t.val * 2 ^ (5 - params.cumLog 2) = 2 * t.val := by
        rw [hdom2]
        ring
      change (-1 : ZMod 257) ^ (j.val + t.val * 2 ^ (5 - params.cumLog 2)) = _
      rw [pow_add, h2t, pow_mul]
      norm_num
    rw [hfib, foldFiber_const (pow_ne_zero _ one_ne_zero)
      (params.arity_cast_ne_zero ⟨1, h1m⟩) (Nat.pow_pos (by omega)) hω1]
  set s := (chals (Fin.last 2)).queryIdxs a
  have hdom2 : 2 ^ (5 - params.totalLog) = 2 := by
    change 2 ^ (5 - friCumLog stepLog 2) = 2
    rw [htot]
    rfl
  have hsmod : s.val % 2 ^ (5 - params.totalLog) = 1 := by rw [hdom2]; exact ha_odd
  have hfin_lt : (friSmoothFinalIdx params s).val < 2 ^ (5 - params.totalLog) :=
    (friSmoothFinalFin params s).isLt
  have hlhs :
      iopProverOracles (friSmoothIOP params) farWord32 () chals (Fin.last 2)
        (friSmoothFinalIdx params s) = -1 := by
    simp only [iopProverOracles, friSmoothIOP, Fin.val_last, padOracle_apply_of_lt _ _ hfin_lt]
    rw [hw2]
    change (-1 : ZMod 257) ^ (s.val % 2 ^ (5 - params.totalLog)) = -1
    rw [hsmod, pow_one]
  have hrhs :
      friSmoothFinalCodeword params
        (iopProverOracles (friSmoothIOP params) farWord32 () chals (Fin.last 2))
        (friSmoothFinalFin params s) = 1 := by
    simp only [friSmoothFinalCodeword, evalLagrange, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, mul_one]
    have h0lt : (⟨0, by decide⟩ : Fin (2 ^ 5)).val < 2 ^ (5 - params.totalLog) :=
      Nat.pow_pos (by omega)
    change padOracle (friSmoothHonestWord params farWord32 2 le_rfl zs)
      (⟨0, by decide⟩ : Fin (2 ^ 5)) = 1
    rw [padOracle_apply_of_lt _ (⟨0, by decide⟩ : Fin (2 ^ 5)) h0lt, hw2]
    rfl
  rw [hlhs, hrhs] at hfin
  exact absurd hfin (by decide)

/-- Concrete smooth FRI rejection of `farWord32` under pure 4-to-1 folding (`![2, 2]`). -/
public theorem farWord32_iopVerify_eq_false_4x4 :
    iopVerify (friSmoothIOP params257Fold4x4) farWord32 sampleChals32
      (iopProverOracles (friSmoothIOP params257Fold4x4) farWord32 () sampleChals32) = false :=
  farWord32_smooth_reject ![2, 2] (fun i => by fin_cases i <;> decide) rfl ⟨4, rfl⟩
    sampleChals32 ⟨⟨0, by decide⟩, rfl⟩

/-- Concrete smooth FRI rejection of `farWord32` under mixed 8-to-1 + 2-to-1 folding (`![3, 1]`).
-/
public theorem farWord32_iopVerify_eq_false_8x2 :
    iopVerify (friSmoothIOP params257Fold8x2) farWord32 sampleChals32
      (iopProverOracles (friSmoothIOP params257Fold8x2) farWord32 () sampleChals32) = false :=
  farWord32_smooth_reject ![3, 1] (fun i => by fin_cases i <;> decide) rfl ⟨2, rfl⟩
    sampleChals32 ⟨⟨0, by decide⟩, rfl⟩

/- ### Part 4: Batched Smooth FRI (`t = 2`) & Threshold Bridges -/

/-- Honest `3`-word affine batch statement on the `32`-point coset. -/
@[expose] public def honestBatchStmt32 : FRIBatchStmt (ZMod 257) 5 2 where
  base := honestWord32
  terms := ![termWord32_0, termWord32_1]

/-- Honest homogeneous linear batch statement (`f₀⁽⁰⁾ = 0`) on the `32`-point coset. -/
def honestLinearStmt32 : FRIBatchStmt (ZMod 257) 5 2 :=
  FRIBatchStmt.linear ![termWord32_0, termWord32_1]

/-- Far `3`-word affine batch statement replacing the second generator word by `farWord32`. -/
@[expose] public def badBatchStmt32 : FRIBatchStmt (ZMod 257) 5 2 where
  base := honestWord32
  terms := ![termWord32_0, farWord32]

public theorem honestBatchStmt32_completeRel_4x4 :
    params257Fold4x4.batchCompletenessRel 2 honestBatchStmt32 () := by
  refine ⟨honestWord32_mem_initialCode_4x4, fun j => ?_⟩
  fin_cases j
  · exact termWord32_0_mem_initialCode
  · exact termWord32_1_mem_initialCode

public theorem honestBatchStmt32_completeRel_8x2 :
    params257Fold8x2.batchCompletenessRel 2 honestBatchStmt32 () :=
  honestBatchStmt32_completeRel_4x4

private theorem honestLinearStmt32_completeRel_4x4 :
    params257Fold4x4.batchCompletenessRel 2 honestLinearStmt32 () := by
  refine ⟨params257Fold4x4.initialCode.zero_mem, fun j => ?_⟩
  fin_cases j
  · exact termWord32_0_mem_initialCode
  · exact termWord32_1_mem_initialCode

public theorem badBatchStmt32_not_mem_batchProximityLang_4x4 :
    badBatchStmt32 ∉ params257Fold4x4.batchProximityLang 2 7 := by
  rintro ⟨D', hcard, _, _, v, hv, hagree⟩
  have hle : D'.card ≤ 16 :=
    card_agree_farWord32_le_16 (hv 1) fun s hs => by
      simpa only [badBatchStmt32, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        (hagree s hs).2 1
  have hcard' : 32 - 7 ≤ D'.card := hcard
  omega

public theorem badBatchStmt32_not_mem_batchProximityLang_8x2 :
    badBatchStmt32 ∉ params257Fold8x2.batchProximityLang 2 7 :=
  badBatchStmt32_not_mem_batchProximityLang_4x4

/-- Concrete 4-round batched challenge vector on the `32`-point coset. -/
def sampleBatchChals32 : Fin 4 → FRIBatchChal (ZMod 257) 5 6 2 :=
  Fin.cases
    ⟨![7, 13], 0, (sampleChals32 0).queryIdxs⟩
    (fun j => ⟨![0, 0], (sampleChals32 j).foldScalar, (sampleChals32 j).queryIdxs⟩)

example :
    ((friSmoothBatchIOP params257Fold4x4 2).queries honestBatchStmt32 sampleBatchChals32).all
      (fun p => p.1 != 0) = true := by
  rw [List.all_eq_true]
  intro p hp
  exact bne_iff_ne.mpr
    (round_ne_zero_of_mem_friSmoothBatchQueries params257Fold4x4 2 sampleBatchChals32 hp)

example (answers : List (ZMod 257)) :
    friSmoothBatchDecide params257Fold4x4 2
        ⟨fun s => if s = ⟨0, by decide⟩ then honestWord32 s + 1 else honestWord32 s,
          ![termWord32_0, termWord32_1]⟩
        sampleBatchChals32 answers =
      friSmoothBatchDecide params257Fold4x4 2 honestBatchStmt32 sampleBatchChals32 answers := by
  refine friSmoothBatchDecide_congr_inputQueries params257Fold4x4 2 sampleBatchChals32
    (fun s hs => ?_) answers
  have hs_ne : s ≠ ⟨0, by decide⟩ := by
    intro h0
    subst h0
    exact absurd hs (by decide)
  exact ⟨by simp only [honestBatchStmt32, hs_ne, ↓reduceIte], fun _ => rfl⟩

private def constSmoothBatchFS (_ : FRIBatchStmt (ZMod 257) 5 2) (rts : List (List Bool)) :
    FRIBatchChal (ZMod 257) 5 6 2 :=
  sampleBatchChals32 ⟨rts.length % 4, Nat.mod_lt _ (by omega)⟩

example :
    bcsVerify (friSmoothBatchIOP params257Fold4x4 2) (fun _ => idHash) [] (encZMod (p := 257))
      constSmoothBatchFS honestBatchStmt32
      (bcsProve (friSmoothBatchIOP params257Fold4x4 2) (fun _ => idHash) [] (encZMod (p := 257))
        constSmoothBatchFS honestBatchStmt32 ()) = true :=
  friSmoothBatchBCS_verify_prove_eq_true params257Fold4x4 2 (fun _ => idHash) [] length_polyHash
    (encZMod (p := 257)) constSmoothBatchFS honestBatchStmt32_completeRel_4x4

example (prf : BCSProof 4 (ZMod 257)) (hops : ∀ op ∈ prf.openings, op.path.length ≤ 5) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM (friSmoothBatchIOP params257Fold8x2 2) (encZMod (p := 257))
        honestBatchStmt32 prf)
      (params257Fold8x2.proofOracleQueries * 6) :=
  isCostBounded_bcsMTCost_friSmoothBatchVerifyROM params257Fold8x2 2 (encZMod (p := 257))
    honestBatchStmt32 prf hops

example :
    let e := 2 ^ 5 - ⌈(3 / 4 : ℝ) * (2 ^ 5 : ℝ)⌉₊
    e < 2 ^ 5 ∧ (((2 ^ 5 - e - 1 : ℕ) : ℝ) / (2 ^ 5 : ℝ)) < (3 / 4 : ℝ) ∧
      (e : ℝ) / (2 ^ 5 : ℝ) ≤ 1 - (3 / 4 : ℝ) :=
  friBatchCeilThreshold_bounds 5 (by norm_num) (by norm_num)

example :
    let B := ⌊(3 / 4 : ℝ) * (2 ^ 5 : ℝ)⌋₊
    let e := 2 ^ 5 - 1 - B
    ((∀ (D' : Finset (Fin 32)) (v₀ : OracleTable 5 (ZMod 257)),
        v₀ ∈ params257Fold4x4.initialCode →
        ∀ v : Fin 2 → OracleTable 5 (ZMod 257),
          (∀ j, v j ∈ params257Fold4x4.initialCode) →
          (∀ s ∈ D', badBatchStmt32.base s = v₀ s ∧ ∀ j, badBatchStmt32.terms j s = v j s) →
          (D'.card : ℝ) / (2 ^ 5 : ℝ) ≤ (3 / 4 : ℝ)) ↔
      badBatchStmt32 ∉ params257Fold4x4.batchProximityLang 2 e) ∧
      B < 2 ^ 5 ∧ 2 ^ 5 - e - 1 = B ∧
      (B : ℝ) / (2 ^ 5 : ℝ) ≤ (3 / 4 : ℝ) ∧ (e : ℝ) / (2 ^ 5 : ℝ) < 1 - (3 / 4 : ℝ) :=
  friBatchFloorThreshold_bounds params257Fold4x4.initialCode 2 badBatchStmt32
    (by norm_num) (by norm_num)

/- ### Part 5: Exact Binary Specialization Equivalence (`FRIParams.toSmooth`) -/

-- Exact agreement on malformed short answer lists (`[]`, `[0]`, `[0, 1]`).
example (answers : List (ZMod 257)) :
    friDecide params257 honestWord sampleChals answers =
      friSmoothDecide params257.toSmooth honestWord sampleChals answers :=
  rfl

example :
    friDecide params257 honestWord sampleChals [0, 1] =
      friSmoothDecide params257.toSmooth honestWord sampleChals [0, 1] :=
  rfl

end CslibFrontierTests.Crypto.FRISmooth

end
