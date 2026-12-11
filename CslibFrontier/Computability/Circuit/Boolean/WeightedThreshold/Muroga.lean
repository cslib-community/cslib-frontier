/-
Copyright (c) 2026 Samuel Schlesinger, Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Neel Patel, Alexey Cherepanov, Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.Span.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Muroga's real-to-integer linear threshold weight-bounding theorem

Every `k`-ary linear threshold function `ltfEval w θ` with arbitrary real weights `w : Fin k → ℝ`
and threshold `θ : ℝ` is represented identically on `BitString k`—both inclusively (`intLtfEval`)
and strictly (`θ_int < ∑ i, w_int i * (x i).toNat`)—by integer weights `w_int : Fin k → ℤ` and
threshold `θ_int : ℤ` satisfying support preservation (`w_int i ≠ 0 → w i ≠ 0`) and Hadamard
magnitude bounds `(w_int i).natAbs ^ 2 ≤ (k + 1) ^ (k + 1)` and
`θ_int.natAbs ^ 2 ≤ (k + 1) ^ (k + 1)`. Since `(k + 1) ^ (k + 1) ≤ ((k + 1).factorial) ^ 2`, every
integer weight and threshold is also at most `(k + 1).factorial` and fits in
`murogaBitWidth k = k * (Nat.log 2 (k + 1) + 1)` bits.

The proof restricts to the active coordinate support `ltfSupport w`, normalizes the separation
margin on `{0, 1}^{k'}` to `≥ 1`, descends to a vertex via `Matrix.exists_tight_add_smul`, extracts
`k' + 1` linearly independent tight `{-1, 0, 1}` rows, and clears denominators via Cramer's rule
(`Matrix.map_cramer_eq_det_smul`) with Hadamard's determinant inequality
(`Matrix.norm_det_sq_le_card_pow_mul_of_norm_le`). Applying Hadamard directly to uncentered
`{-1, 0, 1}` matrices bounds both `|w_int i|` and `|θ_int|` uniformly by `(k + 1)^{(k + 1) / 2}`
(without the `2^{-k}` `{±1/2}`-centering factor of [Muroga1971], Theorem 9.3.2.1).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.intLtfEval`: computable integer-weight linear
  threshold evaluation on `BitString k` with ties accepted.
* `Cslib.Circuits.Boolean.WeightedThreshold.murogaBitWidth`: explicit `O(k log (k + 2))` bit-width
  bound `k * (Nat.log 2 (k + 1) + 1)` satisfying `(k + 1).factorial ≤ 2 ^ murogaBitWidth k`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_int_sep_of_real_sep`: Hadamard-bounded integer
  solution of a spanning `{-1, 0, 1}` separation system `1 ≤ R j ⬝ᵥ v`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_intLtfEval_eq_ltfEval_sq_le`: Muroga's
  real-to-integer threshold theorem (Hadamard form, inclusive and strict realization with support
  preservation).
* `Cslib.Circuits.Boolean.WeightedThreshold.factorial_succ_le_two_pow_murogaBitWidth`:
  `(k + 1).factorial ≤ 2 ^ murogaBitWidth k`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_intLtfEval_eq_ltfEval`: factorial magnitude and
  `ℓ₁` corollary.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_intLtfEval_eq_ltfEval_bitWidth`: bit-width
  corollary bounding every integer weight and threshold by `2 ^ murogaBitWidth k`.

## References

* [S. Muroga, *Threshold Logic and Its Applications*, Wiley-Interscience, 1971][Muroga1971],
  Section 9.3.2 / Theorem 9.3.2.1 (integer weight bounds for linear threshold functions; applied
  directly to uncentered `{-1, 0, 1}` Cramer matrices without the `2^{-k}` centering factor).
* [J. Håstad, *On the size of weights for threshold gates*, SIAM J. Discrete Math. 7(3),
  1994][Hastad1994], Section 3, Theorem 3.2 (signed-input sharpening).
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Module Matrix

/-- Integer-weight linear threshold function `decide (θ ≤ ∑ i, w i * (x i).toNat)` on
`BitString k`, accepting ties to match `ltfEval`. -/
@[expose]
def intLtfEval {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : Bool :=
  decide (θ ≤ ∑ i : Fin k, w i * (x i).toNat)

/-- Evaluating real-weight `ltfEval` on integer-cast weights and threshold equals `intLtfEval`. -/
@[simp]
theorem ltfEval_intCast {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    ltfEval (fun i => (w i : ℝ)) (θ : ℝ) x = intLtfEval w θ x := by
  rw [ltfEval, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum :
      (∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ)) =
        ((∑ i : Fin k, w i * ((x i).toNat : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hsum, Int.cast_le]

/-- Explicit `O(k log (k + 2))` bit-width bound for Muroga's integer weights. -/
@[expose]
def murogaBitWidth (k : ℕ) : ℕ :=
  k * (Nat.log 2 (k + 1) + 1)

private theorem pow_succ_le_factorial_succ_sq (k : ℕ) :
    (k + 1) ^ (k + 1) ≤ ((k + 1).factorial) ^ 2 := by
  let m := k + 1
  have hterm : ∀ i ∈ Finset.range m, m ≤ (i + 1) * (m - i) := fun i hi => by
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsub : m - i = (m - 1 - i) + 1 := by omega
    have hm_eq : m = (m - 1 - i) + i + 1 := by omega
    rw [hsub]
    nlinarith
  have hrefl : (∏ i ∈ Finset.range m, (m - i)) = m.factorial :=
    (Nat.descFactorial_eq_prod_range m m).symm.trans (Nat.descFactorial_self m)
  calc m ^ m
      = ∏ _i ∈ Finset.range m, m := by simp only [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range m, ((i + 1) * (m - i)) := Finset.prod_le_prod hterm
    _ = (∏ i ∈ Finset.range m, (i + 1)) * (∏ i ∈ Finset.range m, (m - i)) :=
        Finset.prod_mul_distrib
    _ = m.factorial ^ 2 := by rw [Finset.prod_range_add_one_eq_factorial, hrefl, sq]

private theorem factorial_succ_le_pow : ∀ k : ℕ, (k + 1).factorial ≤ (k + 1) ^ k
  | 0 => by norm_num
  | k + 1 => by
    rw [Nat.factorial_succ]
    calc (k + 2) * (k + 1).factorial
        ≤ (k + 2) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 2) (factorial_succ_le_pow k)
      _ ≤ (k + 2) * (k + 2) ^ k :=
          Nat.mul_le_mul_left (k + 2) (Nat.pow_le_pow_left (Nat.le_succ (k + 1)) k)
      _ = (k + 2) ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- The `(k + 1).factorial` weight bound fits inside `2 ^ murogaBitWidth k`. -/
theorem factorial_succ_le_two_pow_murogaBitWidth (k : ℕ) :
    (k + 1).factorial ≤ 2 ^ murogaBitWidth k := by
  have hk : k + 1 ≤ 2 ^ (Nat.log 2 (k + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)).le
  calc (k + 1).factorial
      ≤ (k + 1) ^ k := factorial_succ_le_pow k
    _ ≤ (2 ^ (Nat.log 2 (k + 1) + 1)) ^ k := Nat.pow_le_pow_left hk k
    _ = 2 ^ murogaBitWidth k := by rw [← pow_mul, murogaBitWidth, mul_comm]

/-- The bit size of `(2 * k + 2) * ((k + 1).factorial + 1)` is at most `(k + 2) ^ 2`. -/
theorem size_mul_factorial_succ_le_sq (k : ℕ) :
    Nat.size ((2 * k + 2) * ((k + 1).factorial + 1)) ≤ (k + 2) ^ 2 := by
  rw [Nat.size_le]
  have hfact : (k + 1).factorial ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow _
  have hpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h1 : (k + 1) ^ (k + 1) ≤ 2 ^ ((k + 1) * (k + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hpow.le _
  have h2 : (k + 1).factorial + 1 ≤ 2 ^ (1 + (k + 1) * (k + 1)) := by
    have : 0 < 2 ^ ((k + 1) * (k + 1)) := by positivity
    rw [pow_add, pow_one]
    omega
  have h4 : 2 * k + 2 ≤ 2 ^ (k + 1) := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  calc (2 * k + 2) * ((k + 1).factorial + 1)
      ≤ 2 ^ (k + 1) * 2 ^ (1 + (k + 1) * (k + 1)) := Nat.mul_le_mul h4 h2
    _ = 2 ^ (k + 1 + (1 + (k + 1) * (k + 1))) := by rw [← pow_add]
    _ < 2 ^ ((k + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-! ### Vertex descent and Hadamard–Cramer rounding for `{-1, 0, 1}` separation systems -/

section VertexCramer

variable {ι : Type*} [Finite ι] {m : ℕ}

private abbrev toReal (x : Fin m → ℤ) : Fin m → ℝ := fun i => (x i : ℝ)

private noncomputable def tight (r : ι → Fin m → ℝ) (v : Fin m → ℝ) : Set (Fin m → ℝ) :=
  r '' {j | r j ⬝ᵥ v = 1}

private noncomputable def tightRank (r : ι → Fin m → ℝ) (v : Fin m → ℝ) : ℕ :=
  finrank ℝ (Submodule.span ℝ (tight r v))

private theorem dual_apply_eq_dotProduct (f : Module.Dual ℝ (Fin m → ℝ)) (x : Fin m → ℝ) :
    f x = x ⬝ᵥ fun i => f (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

private theorem exists_tightRank_lt (r : ι → Fin m → ℝ)
    (hspan : Submodule.span ℝ (Set.range r) = ⊤) {v : Fin m → ℝ}
    (hv : ∀ j, 1 ≤ r j ⬝ᵥ v) (hlt : Submodule.span ℝ (tight r v) ≠ ⊤) :
    ∃ v' : Fin m → ℝ, (∀ j, 1 ≤ r j ⬝ᵥ v') ∧ tightRank r v < tightRank r v' := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨f₀, hf₀, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
  obtain ⟨j₀, hj₀⟩ : ∃ j, f₀ (r j) ≠ 0 := by
    by_contra! h
    have : Submodule.span ℝ (Set.range r) ≤ LinearMap.ker f₀ :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
    rw [hspan, top_le_iff] at this
    exact hf₀ (LinearMap.ker_eq_top.mp this)
  let f : Module.Dual ℝ (Fin m → ℝ) := if f₀ (r j₀) < 0 then f₀ else -f₀
  have hfj₀ : f (r j₀) < 0 := by
    dsimp only [f]; split_ifs with h
    · exact h
    · simp only [LinearMap.neg_apply, neg_neg_iff_pos]
      exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hj₀)
  have hfker : Submodule.span ℝ (tight r v) ≤ LinearMap.ker f := fun x hx => by
    have h0 := hker hx
    simp only [LinearMap.mem_ker, f] at h0 ⊢
    split_ifs <;> simp [h0]
  set d : Fin m → ℝ := fun i => f (Pi.single i 1)
  have hfd (x : Fin m → ℝ) : f x = x ⬝ᵥ d := dual_apply_eq_dotProduct f x
  let A : Matrix ι (Fin m) ℝ := -(Matrix.of r)
  have hA (z : Fin m → ℝ) (j : ι) : (A *ᵥ z) j = -(r j ⬝ᵥ z) :=
    congrFun (Matrix.neg_mulVec z (Matrix.of r)) j
  have hle : A *ᵥ v ≤ fun _ => (-1 : ℝ) := fun j => by rw [hA]; exact neg_le_neg (hv j)
  have hdir : 0 < (A *ᵥ d) j₀ := by simpa only [hA, neg_pos, ← hfd] using hfj₀
  obtain ⟨t, j₁, hj₁, hfeas, htight⟩ := Matrix.exists_tight_add_smul hle hdir
  have hj₁d : r j₁ ⬝ᵥ d < 0 := by simpa only [hA, neg_pos] using hj₁
  have hsub : tight r v ⊆ tight r (v + t • d) := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    have h0 : f (r j) = 0 := hfker (Submodule.subset_span ⟨j, hj, rfl⟩)
    change r j ⬝ᵥ (v + t • d) = 1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hfd, h0, mul_zero, add_zero, hj]
  have hj₁t : r j₁ ∈ tight r (v + t • d) :=
    ⟨j₁, by change r j₁ ⬝ᵥ (v + t • d) = 1; simpa only [hA, neg_inj] using htight, rfl⟩
  have hlt' : Submodule.span ℝ (tight r v) < Submodule.span ℝ (tight r (v + t • d)) :=
    lt_of_le_of_ne (Submodule.span_mono hsub) fun heq => by
      have h0 : f (r j₁) = 0 := hfker (heq ▸ Submodule.subset_span hj₁t)
      rw [hfd] at h0; linarith
  exact ⟨v + t • d, fun j => by simpa only [hA, neg_le_neg_iff] using hfeas j,
    Submodule.finrank_lt_finrank_of_lt hlt'⟩

/-- **Tight linearly independent rows at a vertex**: a feasible polyhedron `{v | ∀ j, 1 ≤ r j ⬝ᵥ v}`
whose rows span `ℝ^m` has a feasible point at which `m` linearly independent rows are tight. -/
private theorem exists_tight_basis (r : ι → Fin m → ℝ)
    (hspan : Submodule.span ℝ (Set.range r) = ⊤)
    (hfeas : ∃ v : Fin m → ℝ, ∀ j, 1 ≤ r j ⬝ᵥ v) :
    ∃ (σ : Fin m → ι) (v : Fin m → ℝ), (∀ j, 1 ≤ r j ⬝ᵥ v) ∧ (∀ k, r (σ k) ⬝ᵥ v = 1) ∧
      LinearIndependent ℝ (fun k => r (σ k)) := by
  classical
  let P : ℕ → Prop := fun k => ∃ v : Fin m → ℝ, (∀ j, 1 ≤ r j ⬝ᵥ v) ∧ k ≤ tightRank r v
  have hP0 : P 0 := let ⟨v, hv⟩ := hfeas; ⟨v, hv, Nat.zero_le _⟩
  obtain ⟨v, hv, hK⟩ := Nat.findGreatest_spec (Nat.zero_le m) hP0
  have htop : Submodule.span ℝ (tight r v) = ⊤ := by
    by_contra hne
    obtain ⟨v', hv', hlt⟩ := exists_tightRank_lt r hspan hv hne
    have hle_m : tightRank r v' ≤ m := (Submodule.finrank_le _).trans_eq (by simp)
    have hPv' : P (tightRank r v') := ⟨v', hv', le_rfl⟩
    have := Nat.le_findGreatest hle_m hPv'
    omega
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (tight r v)
  have : Fintype b := hbli.setFinite.fintype
  let B : Basis b ℝ (Fin m → ℝ) := Basis.mk hbli (by rw [Subtype.range_coe, hbspan, htop])
  have hcard : Fintype.card b = m := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem (k : Fin m) : ∃ j, r j ⬝ᵥ v = 1 ∧ r j = (e k : Fin m → ℝ) := hbsub (e k).property
  choose σ hσ hσr using hmem
  exact ⟨σ, v, hv, hσ, (show (fun k => r (σ k)) = (fun x : b => (x : Fin m → ℝ)) ∘ e from
    funext hσr) ▸ hbli.comp e e.injective⟩

private theorem det_natAbs_sq_le_pow_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, (A i j).natAbs ≤ 1) :
    A.det.natAbs ^ 2 ≤ n ^ n := by
  let A_real : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hhad := Matrix.norm_det_sq_le_card_pow_mul_of_norm_le A_real (C := 1) fun i j => by
    have h1 : ((A i j).natAbs : ℝ) ≤ 1 := by exact_mod_cast hA i j
    simpa only [A_real, RingHom.mapMatrix_apply, Matrix.map_apply, Real.norm_eq_abs,
      eq_intCast, Nat.cast_natAbs, Int.cast_abs] using h1
  have hAdet : A_real.det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hreal_sq : ((A.det.natAbs ^ 2 : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by
    simpa only [hAdet, Real.norm_eq_abs, sq_abs, Fintype.card_fin, one_pow, mul_one,
      Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] using hhad
  exact_mod_cast hreal_sq

/-- **Hadamard–Cramer integer rounding**: if a finite family of `{-1, 0, 1}` rows
`R : ι → Fin m → ℤ` spans `ℝ^m` and admits a real vector `v` with `1 ≤ (toReal (R j)) ⬝ᵥ v` for
all `j`, then there exists an integer vector `u : Fin m → ℤ` with `1 ≤ R j ⬝ᵥ u` for all `j` and
`(u i).natAbs ^ 2 ≤ m ^ m` for all `i`. -/
theorem exists_int_sep_of_real_sep (R : ι → Fin m → ℤ)
    (hR : ∀ j i, (R j i).natAbs ≤ 1)
    (hspan : Submodule.span ℝ (Set.range fun j => (fun i => (R j i : ℝ))) = ⊤)
    (hfeas : ∃ v : Fin m → ℝ, ∀ j, 1 ≤ (fun i => (R j i : ℝ)) ⬝ᵥ v) :
    ∃ u : Fin m → ℤ, (∀ j, 1 ≤ R j ⬝ᵥ u) ∧ ∀ i, (u i).natAbs ^ 2 ≤ m ^ m := by
  classical
  obtain ⟨σ, v, hv, htight, hli⟩ := exists_tight_basis _ hspan hfeas
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun k i => R (σ k) i
  let AR : Matrix (Fin m) (Fin m) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hdetR : AR.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det AR).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := AR)).mp hli)).ne_zero
  have hdet : A.det ≠ 0 := fun h => hdetR <| by
    rw [show AR.det = ((Int.castRingHom ℝ) A.det) from (RingHom.map_det _ _).symm, h, map_zero]
  let w : Fin m → ℤ := A.cramer fun _ => 1
  have hw : toReal w = (A.det : ℝ) • v :=
    Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) (b := fun _ => (1 : ℤ))
      (funext fun k => by
        simpa only [A, Matrix.map_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Int.coe_castRingHom, Int.cast_one] using htight k)
  refine ⟨A.det.sign • w, fun j => ?_, fun i => ?_⟩
  · have hreal : ((R j ⬝ᵥ (A.det.sign • w) : ℤ) : ℝ) =
        ((|A.det| : ℤ) : ℝ) * (toReal (R j) ⬝ᵥ v) := by
      have hdot : toReal (R j) ⬝ᵥ toReal w = ((R j ⬝ᵥ w : ℤ) : ℝ) := by simp [dotProduct]
      rw [dotProduct_smul, smul_eq_mul, Int.cast_mul, ← hdot, hw, dotProduct_smul,
        smul_eq_mul, ← Int.sign_mul_self_eq_abs]
      push_cast; ring
    have h1 : (1 : ℝ) ≤ ((R j ⬝ᵥ (A.det.sign • w) : ℤ) : ℝ) := by
      rw [hreal]; cast_nlinarith [Int.one_le_abs hdet, hv j]
    exact_mod_cast h1
  · have hcol (r c : Fin m) : ((A.updateCol i fun _ => (1 : ℤ)) r c).natAbs ≤ 1 := by
      rw [Matrix.updateCol_apply]; split_ifs
      · exact le_rfl
      · exact hR (σ r) c
    have hsq : (w i).natAbs ^ 2 ≤ m ^ m := by
      simpa only [w, Matrix.cramer_apply] using det_natAbs_sq_le_pow_self _ hcol
    have hsign : A.det.sign.natAbs = 1 := by
      have h := Int.abs_sign_of_ne_zero hdet
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    simpa only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, hsign, one_mul] using hsq

end VertexCramer

/-! ### Muroga's theorem on `BitString k` -/

private theorem snoc_dotProduct_snoc {R : Type*} [CommSemiring R] {N : ℕ} (x y : Fin N → R)
    (a b : R) :
    (Fin.snoc x a : Fin (N + 1) → R) ⬝ᵥ Fin.snoc y b = x ⬝ᵥ y + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

private theorem span_ltfRows_eq_top (N : ℕ) (sgn : BitString N → ℤ)
    (hsgn : ∀ x, sgn x * sgn x = 1) :
    Submodule.span ℝ
      (Set.range fun x : BitString N =>
        toReal (sgn x • Fin.snoc (fun i : Fin N => ((x i).toNat : ℤ)) (-1))) = ⊤ := by
  set val : BitString N → Fin N → ℤ := fun x i => ((x i).toNat : ℤ)
  set S := Submodule.span ℝ (Set.range fun x : BitString N =>
    toReal (sgn x • Fin.snoc (val x) (-1)))
  have hmem (x : BitString N) : toReal (Fin.snoc (val x) (-1)) ∈ S := by
    have hsq : (sgn x : ℝ) * sgn x = 1 := by exact_mod_cast hsgn x
    have hsmul : toReal (Fin.snoc (val x) (-1)) =
        (sgn x : ℝ) • toReal (sgn x • Fin.snoc (val x) (-1)) := by
      funext k
      simp only [toReal, Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← mul_assoc, hsq, one_mul]
    rw [hsmul]
    exact S.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
  have hlast : (Pi.single (Fin.last N) 1 : Fin (N + 1) → ℝ) ∈ S := by
    convert S.neg_mem (hmem fun _ => false) using 1
    funext k
    induction k using Fin.lastCases with
    | last => simp [toReal]
    | cast i => simp [toReal, val, Fin.castSucc_ne_last]
  have hcast (i : Fin N) : (Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) ∈ S := by
    convert S.add_mem (hmem fun j => decide (j = i)) hlast using 1
    funext k
    induction k using Fin.lastCases with
    | last => simp [toReal, Fin.castSucc_ne_last]
    | cast j =>
      by_cases hij : j = i
      · subst hij; simp [toReal, val, Fin.castSucc_ne_last]
      · simp [toReal, val, hij, Fin.castSucc_ne_last, (Fin.castSucc_injective N).ne hij]
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (N + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction k using Fin.lastCases with
  | last => simpa using hlast
  | cast i => simpa using hcast i

private theorem exists_real_sep_of_ltf {N : ℕ} (w : Fin N → ℝ) (θ : ℝ) :
    ∃ v : Fin (N + 1) → ℝ, ∀ x : BitString N,
      1 ≤ toReal ((if ltfEval w θ x then (1 : ℤ) else -1) •
        Fin.snoc (fun i : Fin N => ((x i).toNat : ℤ)) (-1)) ⬝ᵥ v := by
  classical
  set sgn : BitString N → ℤ := fun x => if ltfEval w θ x then 1 else -1
  set sumW : BitString N → ℝ := fun x => ∑ i : Fin N, w i * (x i).toNat
  have hdot (v : Fin N → ℝ) (t : ℝ) (x : BitString N) :
      toReal (sgn x • Fin.snoc (fun i : Fin N => ((x i).toNat : ℤ)) (-1)) ⬝ᵥ Fin.snoc v t =
        (sgn x : ℝ) * ((∑ i : Fin N, v i * (x i).toNat) - t) := by
    have hrow : toReal (sgn x • Fin.snoc (fun i : Fin N => ((x i).toNat : ℤ)) (-1)) =
        Fin.snoc (fun i => (sgn x : ℝ) * ((x i).toNat : ℝ)) (-(sgn x : ℝ)) := by
      funext k
      induction k using Fin.lastCases <;> simp [toReal]
    rw [hrow, snoc_dotProduct_snoc]
    sum_ring [dotProduct]
  set F : Finset (BitString N) := univ.filter fun x => ltfEval w θ x = false
  by_cases hF : F.Nonempty
  · set m := F.sup' hF sumW
    have hm_lt : m < θ :=
      (sup'_lt_iff hF).mpr fun x hx => by
        have hfx : ltfEval w θ x = false := (mem_filter.mp hx).2
        rw [ltfEval, decide_eq_false_iff_not, not_le] at hfx
        exact hfx
    set δ := (θ - m) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    refine ⟨Fin.snoc (fun i => (1 / δ) * w i) ((1 / δ) * ((θ + m) / 2)), fun x => ?_⟩
    rw [hdot]
    have hfac : (∑ i : Fin N, (1 / δ) * w i * (x i).toNat) - (1 / δ) * ((θ + m) / 2) =
        (sumW x - (θ + m) / 2) / δ := by
      simp only [sumW, mul_assoc, ← Finset.mul_sum]; ring
    rw [hfac]
    cases hfx : ltfEval w θ x
    · have hle_m : sumW x ≤ m := le_sup' sumW (mem_filter.mpr ⟨mem_univ x, hfx⟩)
      simp only [sgn, hfx, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
      rw [neg_one_mul, ← neg_div, le_div_iff₀ hδ]
      linarith
    · have hge_θ : θ ≤ sumW x := by simpa only [ltfEval, decide_eq_true_eq] using hfx
      simp only [sgn, hfx, ↓reduceIte, Int.cast_one, one_mul, le_div_iff₀ hδ]
      linarith
  · refine ⟨Fin.snoc (fun _ => 0) (-1), fun x => ?_⟩
    rw [hdot]
    have htr : ltfEval w θ x = true := by
      by_contra h
      exact hF ⟨x, mem_filter.mpr ⟨mem_univ x, Bool.eq_false_iff.mpr h⟩⟩
    simp [sgn, htr]

/-- **Muroga's Real-to-Integer Linear Threshold Weight-Bounding Theorem (Hadamard form).**
For every `k : ℕ`, real weight vector `w : Fin k → ℝ`, and real threshold `θ : ℝ`, there exist
integer weights `w_int : Fin k → ℤ` and threshold `θ_int : ℤ` representing `ltfEval w θ` both
inclusively (`intLtfEval`) and strictly (`θ_int < ∑ i, w_int i * (x i).toNat`), preserving zero
weights (`w_int i ≠ 0 → w i ≠ 0`) and satisfying `(w_int i).natAbs ^ 2 ≤ (k + 1) ^ (k + 1)` and
`θ_int.natAbs ^ 2 ≤ (k + 1) ^ (k + 1)` ([Muroga1971], Section 9.3.2, uncentered form). -/
theorem exists_intLtfEval_eq_ltfEval_sq_le {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w_int : Fin k → ℤ) (θ_int : ℤ),
      (∀ x : BitString k, intLtfEval w_int θ_int x = ltfEval w θ x) ∧
      (∀ x : BitString k,
        decide (θ_int < ∑ i : Fin k, w_int i * (x i).toNat) = ltfEval w θ x) ∧
      (∀ i : Fin k, w_int i ≠ 0 → w i ≠ 0) ∧
      (∀ i : Fin k, (w_int i).natAbs ^ 2 ≤ (k + 1) ^ (k + 1)) ∧
      θ_int.natAbs ^ 2 ≤ (k + 1) ^ (k + 1) := by
  classical
  set S := ltfSupport w
  set k' := #S
  have hk' : k' ≤ k := (card_le_univ S).trans_eq (Fintype.card_fin k)
  let e : Fin k' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w' : Fin k' → ℝ := fun j => w (e j)
  let sgn : BitString k' → ℤ := fun y => if ltfEval w' θ y then 1 else -1
  let R : BitString k' → Fin (k' + 1) → ℤ :=
    fun y => sgn y • Fin.snoc (fun j : Fin k' => ((y j).toNat : ℤ)) (-1)
  have hR (y : BitString k') (idx : Fin (k' + 1)) : (R y idx).natAbs ≤ 1 := by
    have hs : (sgn y).natAbs = 1 := by simp only [sgn]; split_ifs <;> rfl
    simp only [R, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, hs, one_mul]
    induction idx using Fin.lastCases with
    | last => simp
    | cast j => simpa using Bool.toNat_le (y j)
  have hspan := span_ltfRows_eq_top k' sgn fun y => by simp only [sgn]; split_ifs <;> norm_num
  obtain ⟨u, hu, hub⟩ := exists_int_sep_of_real_sep R hR hspan (exists_real_sep_of_ltf w' θ)
  let w_int : Fin k → ℤ := fun i => if h : i ∈ S then u (e.symm ⟨i, h⟩).castSucc else 0
  let θ_int : ℤ := u (Fin.last k')
  have hpow : (k' + 1) ^ (k' + 1) ≤ (k + 1) ^ (k + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsumR (x : BitString k) :
      ∑ i : Fin k, w i * (x i).toNat = ∑ j : Fin k', w' j * (x (e j)).toNat := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by
      rw [mem_ltfSupport, not_not] at hi; simp [hi]]
    exact (sum_coe_sort S fun i => w i * (x i).toNat).symm.trans
      (Fintype.sum_equiv e (fun j : Fin k' => w' j * (x (e j)).toNat)
        (fun s : S => w s * (x s).toNat) fun _ => rfl).symm
  have hsumZ (x : BitString k) :
      ∑ i : Fin k, w_int i * (x i).toNat = ∑ j : Fin k', u j.castSucc * (x (e j)).toNat := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by simp [w_int, hi]]
    exact (sum_coe_sort S fun i => w_int i * (x i).toNat).symm.trans
      (Fintype.sum_equiv e.symm (fun s : S => w_int s * (x s).toNat)
        (fun j : Fin k' => u j.castSucc * (x (e j)).toNat) fun s => by
          simp [w_int, s.property])
  have hsep (x : BitString k) :
      1 ≤ (if ltfEval w θ x then (1 : ℤ) else -1) *
        ((∑ i : Fin k, w_int i * (x i).toNat) - θ_int) := by
    have hltf : ltfEval w θ x = ltfEval w' θ (fun j => x (e j)) := by
      simp only [ltfEval, hsumR]
    have h1 := hu (fun j => x (e j))
    have hu_snoc : u = Fin.snoc (fun j : Fin k' => u j.castSucc) θ_int := by
      funext idx; induction idx using Fin.lastCases <;> simp [θ_int]
    have hrow : R (fun j => x (e j)) ⬝ᵥ u =
        sgn (fun j => x (e j)) * ((∑ i : Fin k, w_int i * (x i).toNat) - θ_int) := by
      rw [hu_snoc, show R (fun j => x (e j)) = _ from rfl, smul_dotProduct, snoc_dotProduct_snoc,
        hsumZ, smul_eq_mul]
      simp only [dotProduct]
      rw [Finset.sum_congr rfl fun j _ => mul_comm ((x (e j)).toNat : ℤ) (u j.castSucc)]
      ring
    rw [hrow] at h1
    simpa only [sgn, ← hltf] using h1
  refine ⟨w_int, θ_int, fun x => ?_, fun x => ?_, fun i hi => ?_, fun i => ?_,
    (hub (Fin.last k')).trans hpow⟩
  · have h := hsep x
    cases hf : ltfEval w θ x <;> simp only [hf, intLtfEval, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  · have h := hsep x
    cases hf : ltfEval w θ x <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  · by_contra h0
    have hnot : i ∉ S := by simp [S, h0]
    exact hi (by simp [w_int, hnot])
  · by_cases hi : i ∈ S
    · simp only [w_int, hi, ↓reduceDIte]
      exact (hub _).trans hpow
    · simp [w_int, hi]

/-- **Muroga's Theorem (factorial corollary).**
Derived from `exists_intLtfEval_eq_ltfEval_sq_le` and `pow_succ_le_factorial_succ_sq`: every real
linear threshold function has integer weights and threshold bounded by `(k + 1).factorial` (and
`ℓ₁`-norm at most `k * (k + 1).factorial`), realizing `ltfEval w θ` both inclusively and
strictly. -/
theorem exists_intLtfEval_eq_ltfEval {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w_int : Fin k → ℤ) (θ_int : ℤ),
      (∀ x : BitString k, intLtfEval w_int θ_int x = ltfEval w θ x) ∧
      (∀ x : BitString k,
        decide (θ_int < ∑ i : Fin k, w_int i * (x i).toNat) = ltfEval w θ x) ∧
      (∀ i : Fin k, (w_int i).natAbs ≤ (k + 1).factorial) ∧
      θ_int.natAbs ≤ (k + 1).factorial ∧
      (∑ i : Fin k, (w_int i).natAbs) ≤ k * (k + 1).factorial := by
  obtain ⟨w_int, θ_int, heq, hstrict, _, hw_sq, hθ_sq⟩ := exists_intLtfEval_eq_ltfEval_sq_le w θ
  have hfac_sq := pow_succ_le_factorial_succ_sq k
  have hw_abs (i : Fin k) : (w_int i).natAbs ≤ (k + 1).factorial :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ((hw_sq i).trans hfac_sq)
  have hθ_abs : θ_int.natAbs ≤ (k + 1).factorial :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hθ_sq.trans hfac_sq)
  have hW₁_le : (∑ i : Fin k, (w_int i).natAbs) ≤ k * (k + 1).factorial :=
    (Finset.sum_le_sum fun i _ => hw_abs i).trans_eq (by simp)
  exact ⟨w_int, θ_int, heq, hstrict, hw_abs, hθ_abs, hW₁_le⟩

/-- **Muroga's Theorem (bit-width corollary).**
Every `k`-ary real-weight linear threshold function equals `intLtfEval w_int θ_int` (and strictly
`θ_int < ∑ i, w_int i * (x i).toNat`) for integer weights and threshold bounded in magnitude by
`2 ^ murogaBitWidth k`, where `murogaBitWidth k = k * (Nat.log 2 (k + 1) + 1)`. -/
theorem exists_intLtfEval_eq_ltfEval_bitWidth {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w_int : Fin k → ℤ) (θ_int : ℤ),
      (∀ x : BitString k, intLtfEval w_int θ_int x = ltfEval w θ x) ∧
      (∀ x : BitString k,
        decide (θ_int < ∑ i : Fin k, w_int i * (x i).toNat) = ltfEval w θ x) ∧
      (∀ i : Fin k, (w_int i).natAbs ≤ 2 ^ murogaBitWidth k) ∧
      θ_int.natAbs ≤ 2 ^ murogaBitWidth k := by
  obtain ⟨w_int, θ_int, heq, hstrict, hw, hθ, _⟩ := exists_intLtfEval_eq_ltfEval w θ
  have hfac := factorial_succ_le_two_pow_murogaBitWidth k
  exact ⟨w_int, θ_int, heq, hstrict, fun i => (hw i).trans hfac, hθ.trans hfac⟩

end Cslib.Circuits.Boolean.WeightedThreshold
